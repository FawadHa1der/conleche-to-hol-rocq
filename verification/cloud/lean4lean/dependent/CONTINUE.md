# Continuing the injectivity work

**Cancellation checkpoint.** Read [Closed tests and a fresh variable](../indexed/cancel/README.md)
and the [illustrated article](https://fawadha1der.github.io/conleche-to-hol-rocq/discoveries/).
Run `python3 -B indexed/cancel/replay.py` from `verification/cloud/lean4lean`.
The exact dependent product field now holds for the reachable singleton.
Every closed box reduces to a constructor. Even all closed inputs together
fail to distinguish the identity and rebuild functions, although a fresh
variable distinguishes them in every well-formed extension.

**Opaque replay checkpoint.** [Public](../indexed/cancel/Public.v) runs both
submissions through the unchanged checker at fuel 12. Both histories
are reachable. Only the repaired history is realizable. Both have
the very same rebuilt environment. No predicate of that environment
alone can decide history validity on these inputs. The separation
persists under identical ordinary rows if the repaired extension is
realizable. Keep evidence about the checked bodies. For certification
read Public.conditional_certification and Gap.exact_premise.

**Fresh field checkpoint.** [Field](../indexed/cancel/Field.v) proves a complete
constructor test for two waiting functions and conditional cancellation
under a visibility or proof hypothesis. [OneSide](../indexed/cancel/OneSide.v)
shows the one-sided test fails. [Projector](../indexed/cancel/Projector.v)
classifies its fixed points. [Repair](../indexed/cancel/Repair.v) builds a
well-typed replacement from the submitted value. The original remains
invalid. [Carrier](../indexed/cancel/Carrier.v) shows unrestricted cancellation
even for constant motives and methods would suffice for injectivity.
Next isolate a witness for a waiting right endpoint in the smaller
context, starting from a genuine equality in the larger one. Constructor
agreement alone is insufficient.

The open target is [Fresh.fresh_test](../indexed/cancel/Fresh.v), equivalent to
`DefEqInjectivity Reach.Positive.model`. Work on comparisons of functions
applied to one generic argument, removing only the extra bottom binder.
[Visible](../indexed/cancel/Visible.v) constructs comparison trees on a one-sided
fragment. [Trees](../indexed/cancel/Trees.v) reads them back. Arbitrary blocked
eliminations over fresh variables still need justification. Do not assume
all equalities have trees or that closed tests imply generic equality.
See [Gap.conditional](../indexed/reach/Gap.v) for the certified admission consequence.
Keep both completion flags false. The separate full audit remains paused.

## Earlier Reach checkpoint

**Reach checkpoint through `3e69c170a`.** Start at
[Reach](../indexed/reach/README.md) and [ADVANCE](../indexed/ADVANCE.md).
Readable admission from a reachable well-formed history fails for a
generated one-field structure. Reachability plus full certification
remains open. [Gate](../indexed/reach/Gate.v) gives an exact criterion.
[Pull.remaining](../indexed/reach/Pull.v) isolates product cancellation
and cancellation of a constant lambda over a bottom type for the
candidate prefix. Recheck `indexed/reach/replay.py` before building.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Earlier checkpoints

**Checkpoint following `57a0e2c71`.** [FibreCheck](../indexed/fibrecheck/README.md) answers the
ordinary admission question negatively for arbitrary certified prefixes.
The example is unreachable from empty under the two admission APIs.
Continue with readable, reachable histories using `Counts.shape` to
recover generated block boundaries. Preserve the earlier audits and keep
`full_port_complete=false` and `proof_acceptance=false`.

**Checkpoint following `740f7afee`.** Read [ADVANCE](../indexed/ADVANCE.md)
and [REPLAY](../indexed/REPLAY.md). [Grove](../indexed/grove/README.md)
proves the 34-node minimum across all numeral application trees in
its grammar. [Canopy](../indexed/canopy/README.md) proves the exact
selector spectrum and universal typing threshold after the specified
extensions of the two-constructor eliminator. Positive bounded models
have universal arrow programs but fail general preservation. The
typed common-bottom fragment retains WHNF preservation. [Verdict](../indexed/verdict/README.md)
isolates the remaining executable disagreement, including identical
rejection profiles with arbitrary weak-head behavior. S(1) is conditional
for public admission. Recheck the local obligations of readable
accepted declarations on certified prefixes next. Preserve historical
audits and keep `full_port_complete=false` and `proof_acceptance=false`.
The 195-target audit remains open.

---

**Checkpoint following `9c41e3bab`.** See [ADVANCE](../indexed/ADVANCE.md),
[Chord](../indexed/chord/README.md) and [REPLAY](../indexed/REPLAY.md).
The 34-node split is now proved and minimal in the left-associated
three-numeral grammar with factors ≥ 2. The same pending-operand
invariant gives double-exponential rounds in a linear-size family.
The wider search across 185 bodies is experimental. Next prove its
lower bound. S(1) and the 195-target audit remain open.
Keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `6e7fbfbb1`.** See [ADVANCE](../indexed/ADVANCE.md),
[Weave](../indexed/weave/README.md) and [REPLAY](../indexed/REPLAY.md).
Two checked independent rows now separate normal and eager reduction
on the same typed query. The outer doubling family costs 2ⁿ + 2 rounds
at depth n + 3 with checking fuel 2. The normal cutoff is 16 and
the eager cutoff is 19. Original certificate equality and readback,
frame chains and the two opposed Scott outcomes are covered in the
specified common-bottom fragment. A smaller Church triple is still
experimental. Next formalize its pending operand recurrence.
Preserve the open S(1) and 195-target obligations and keep
`full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `6d21c0cfe`.** See [ADVANCE](../indexed/ADVANCE.md),
[the three cases](../indexed/least/README.md) and
[REPLAY](../indexed/REPLAY.md). The weak head of the open body now
decides halting reflection and the internal Scott test for every
admitted one-row arrow program in the common-bottom family. Applied
variables permit universal raw computation after padding even when
no static probe succeeds. A typed structural interpretation computes
least fuel, including open programs. Two actual accepted declarations
with a linear-size body can require exponential evaluation fuel while
checking at two. Next prove the two-declaration composition test in
ADVANCE. The result concerns raw replacements of admitted definitions.
S(1) remains conditional, the 195-target audit remains open and both
`full_port_complete=false` and `proof_acceptance=false` stay in force.

---

**Checkpoint following `6be78c561`.** See [ADVANCE](../indexed/ADVANCE.md),
[the probe and direct graph proofs](../indexed/relay/README.md),
[the completed width spectrum](../indexed/binarycost/README.md) and
[REPLAY](../indexed/REPLAY.md). The guarded public planner now
handles arbitrary per-body budgets. On closed raw arrow-labelled
programs, full residual stabilization is equivalent to weak-head
halting. The exact public payload result is visible at a one-unit
fuel offset. The identity-wrapped graph family has direct original
histories, exact public checks and typed output preservation.
At checking fuel seven each successive meter depth still separates
two accepted sites. A different checked example defeats all depths
despite successful evaluation. Next obtain least budgets for closed
compatible inputs and verify the surrounding admission separately.
The two recursive checks each cover 800 libraries with 253 new
closed assumption queries. S(1) remains conditional and the
195-target audit remains open. Keep `full_port_complete=false`
and `proof_acceptance=false`.

---

**Checkpoint following `8b99c041e`.** Start at [ADVANCE](../indexed/ADVANCE.md),
[exact depth](../indexed/total/README.md), [the guarded beta step](../indexed/beta/README.md),
[let programs and joint prices](../indexed/zeta/README.md) and
[REPLAY](../indexed/REPLAY.md). Head-let analysis has a computable
least sufficient table depth. No depth uniform in checking fuel and
declaration count suffices. Two accepted functions with the same
executable equality test and bounded observations still disagree on
halting reflection for raw inputs. A guarded operational beta lemma
addresses the local step. Next lift it to public evaluation and
probe the pair again. The graph typing proofs use translated
equations. Keep S(1) conditional, the 195-target audit open,
`full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `f818dd045`.** Start at
[ADVANCE](../indexed/ADVANCE.md), [the metadata extension](../indexed/peel/README.md),
[the exact maxima](../indexed/slots/README.md),
[the four-target proof](../indexed/forty/README.md) and
[REPLAY](../indexed/REPLAY.md). The metadata reader now distinguishes
the two definitions and gives the exact evaluator equation after
public admission. The Scott argument concerns raw replacements.
Only the specified identity probes receive the translated typing
certificates. A shared 40 body references suffice and are necessary
for the four round-boundary expansion counts. That result does not
imply any selector admission. Keep the marker-family theorem scoped,
S(1) conditional and the 195-target audit open. Both
`full_port_complete=false` and `proof_acceptance=false` remain in force.

---

**Checkpoint following `3f421316e`.** See [ADVANCE](../indexed/ADVANCE.md),
[the counterexample](../indexed/live/Twins.v), the
[arity spectrum](../indexed/live/README.md) and [REPLAY](../indexed/REPLAY.md).
Two definitions pass LeanPort's executable equality check, public
admission and the same closed identity check. Their forwarding
summaries agree. One reflects
halting on all scoped raw replacements. The other succeeds on Ω.
This does not type Ω. The continuation equation now covers arbitrary
residuals. The exact singleton and shared spectra cover all arities.
For a block of metadata identities before another ordinary named call,
[Depth](../indexed/depth/README.md) proves a maximum charge.
Next distinguish the two functions by tracking metadata inside the
lambda and charging the beta step correctly. Preserve all historical
evidence, S(1) as a hypothesis and the open 195-target audit.
Keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `f7b0b930a`.** Start with [ADVANCE](../indexed/ADVANCE.md)
and [REPLAY](../indexed/REPLAY.md). [Named forwarding](../indexed/link/README.md)
now agrees with the indexed costs and full residuals. Successful
admission from empty forces chronology, and the compressed analysis
also tracks native callbacks. [The binary spectrum](../indexed/count/README.md)
is exactly characterized by addition chains. All attainable
positive costs can be realized by typed identity calls over arbitrary
arrow-tree annotations, with an exact evaluator theorem. The first
binary singleton disagreement on exposure needs 17 declarations.
A single chain for the four policy boundaries needs exactly 26
additions. Next analyze the live eta endpoint and arities above two.
Universal typing is still conditional.
Preserve the historical evidence, leave the 195-target audit open
and keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `48cdff6a2`.** Start at [ADVANCE](../indexed/ADVANCE.md)
and [REPLAY](../indexed/REPLAY.md). Check the active host checkout,
resources and remote before making changes. Preserve historical
evidence. [The exact spectrum](../indexed/MANY.md) resolves the
remaining two-round question at every marker width and depth.
[The mixed reader](../indexed/MIXED-PRIOR.md) finds the least old
dictionary for raw requests and a named query. Its conditional
halting test handles arbitrary per-binder arrow annotations.
[Direct head expansion](../indexed/head/README.md) decides infinite
forwarding even for cyclic tables. Prove agreement of that result
with the indexed cost and whole residual on the common grammar,
then relax the hidden suffix for raw evaluation. Typed certification,
selector hypotheses, the 195-target audit and full correspondences
remain open. Keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `54e491da3`.** Start with [ADVANCE](../indexed/ADVANCE.md)
and [REPLAY](../indexed/REPLAY.md). Check current GitHub history, the
host RAM checkout and actual disk space before working. Preserve
the older checkout and all historical audits.

[The round hierarchy](../indexed/PHASES.md) proves that three
rounds always attain the adaptive optimum in the marker family.
At h=1, k=2 and D≥6 the counts are 29 fixed, 14 in two rounds
and 13 in three. Next work on [the symbolic conjecture](../indexed/SIDE-CONJECTURE.md)
for k≥3. [Inferred prior selection](../indexed/SLICE.md) recovers
the least set of old names and the domain for mixed-prefix
forwarding. Next handle neutral calls to prior assumptions.
The typed conclusion still has premises. Both reviews passed
over 200 archives. The full port and the 195-target audit remain
open. Keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint following `e84dc21e3`.** Read [ADVANCE](../indexed/ADVANCE.md)
and [the replay guide](../indexed/REPLAY.md) first. Verify the RAM
checkout and current GitHub history before working. The older
persistent checkout and historical audits are preserved.

[The complete marker table](../indexed/ATLAS.md) now gives exact
fixed and adaptive counts and height for all splits and depths.
The maximum ratio is 209/81. [Fixed-width ties](../indexed/HARDEST-SPLIT.md)
recur infinitely often. Next study the number of query rounds.
[Mixed-prefix forwarding](../indexed/APPEND-PICK.md) now connects raw
append, public admission, preserved lookups, certification and typed
execution with explicit premises. Next infer the dependency-closed
old name set, distinguishing it from an ordering. This leaves
general hostile-selector admission and the full-port audit open.
Keep `full_port_complete=false` and `proof_acceptance=false`.

---


**Checkpoint after `935f31c70`.** Start with [ADVANCE](../indexed/ADVANCE.md)
and [the new replay guide](../indexed/REPLAY.md). Verify GitHub and
the RAM checkout at `/dev/shm/observer-next` before using the older
persistent checkout. Disk space on the persistent overlay is critical.

[Arbitrary selected names](../indexed/PICK.md) now have public batch
recognition, certification and typed execution, with a precise
native-callback boundary. Next prove append over a certified prefix.
[Two outside coordinates](../indexed/TWO-OUTSIDE.md) give a sharp
29 versus 13 for one marker from depth six. General per-support
lower bounds now separate high winners from a low probe. Next sum
the disjoint supports and build the general decoder. Larger totals
are conjectures. The review covers 182 archives. Preserve the
historical audits and both flags `full_port_complete=false` and
`proof_acceptance=false`.

---

**Checkpoint after `d49fb04a9`.** Read [the current handoff](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). Check GitHub and the
RAM-backed sparse clone `/dev/shm/observer-next` before using the
older persistent checkout, which had about 400 KiB free.

[One outside coordinate](../indexed/ONE-OUTSIDE.md) now has sharp
fixed count A+h+4 and height D+2 for h>0, k=1 and D≥U+2,
including exact-depth promises. At h=k=1 the count rises from
six at D=4 to eight at D=5. Try h=1,k=2,D=6 next.
[Mixed-table recognition](../indexed/STREAM.md) connects a real
lookup scan to the exact weak-head formula. Full public forwarding
streams admit a separate checker equivalence. Certification of
unrelated declarations remains a premise of the typed mixed result.
Next handle fresh noncontiguous names with checked prefix order.
The current review covers 174 archives. Preserve the older audits
and keep `full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint after `8a4ca8e11`.** Start with [current next
steps](../indexed/ADVANCE.md) and [replay](../indexed/REPLAY.md).
[Forwarding under binders](../indexed/COMPOSE.md) now has public
admission, certified typing, counted declarative equations and exact
WHNF costs for arbitrary backward words. The sharp normal and eager
suppression sizes in that grammar are 41 and 49. The nine-definition
maximum at 41 separates the two policies. Universal typing of
arbitrary programs remains conditional.

[Fixed lists](../indexed/DEEP-LISTS.md) attain the adaptive minima
when h ≥ 2, k = 0 and D > U. With h,k positive and D = U+1 they need
one more query, A+3, at the same height D+2. At D ≥ U+2 the lower
bound persists and a checked two-probe counterexample blocks the
same construction. Try the one-marker, one-outside split first.
Both cumulative reviews passed over 168 archives. Only a fraction
of a MiB remained on the persistent disk. Keep
`full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint after `88578e613`.** See the
[current continuation](../indexed/ADVANCE.md), [stored programs](../indexed/SEEDS.md),
[simultaneous optimum](../indexed/SIMULTANEOUS.md) and
[replay instructions](../indexed/REPLAY.md).

Named seeds and stored spines now have exact cost, checking,
conversion, admission and typed residual theorems under the finite
link invariant. In that fragment, typing changes the least size
for a policy separation from 632 to 633. Beyond it,
[Doubling](../indexed/doubling/Doubling.v) proves an exponential
round count. Seventeen declarations pass public admission and
produce a checked separator. Next establish its certified
declarative history and generalize to lists of calls under binders.
For total collapse both adaptive optima hold at once. The deep
fixed-list price remains open. Neither direction establishes
admission of universal selector collapse. Keep both
`full_port_complete=false` and `proof_acceptance=false`.

---

**Checkpoint after `dd6abb6b5`.** Begin with the
[current continuation](../indexed/ADVANCE.md) and [replay guide](../indexed/REPLAY.md).
[Linked computation](../indexed/LINKED.md) now covers both policies,
the Scott diagonal test, a typed history theorem and exact residual
rechecking. A named argument can trigger a native WHNF decline even
when public typing and conversion succeed. This does not establish
admission of the universal selector family.

[Depth and rank costs](../indexed/RANGE.md) close D=U+1 and give
every numerical rank for positive marker count, total collapse at
all splits, and an unbounded reversal of the two query costs at
equal width and depth. [Signal height](../indexed/SIGNAL-HEIGHT.md)
and [shallow fixed lists](../indexed/FLAT.md) address different
resources. Next pursue named seeds and simultaneous optimal height
and count. Preserve earlier evidence, leave Pages aside, and keep
`full_port_complete=false` and `proof_acceptance=false`.

---

**Latest checkpoint after `444ec812c`.** Use
[the continuation](../indexed/ADVANCE.md) and
[the replay guide](../indexed/REPLAY.md). [Heterogeneous spines](../indexed/SPINES.md)
now cover admission of linked calls and public equality. Two admitted
tables agree on the restricted raw observations while differing on
every word containing a particular call. [Named program traces](../indexed/WORDTRACE.md)
characterize the round and erasure conditions for preserving arbitrary
arrow computations and Scott tests. The selector hypothesis for
universal typing remains separate.

[Total collapse](../indexed/TRIPLES.md) has exact adaptive cost A+3 for
one hidden level and a public marker output with positive marker count
and width U ≥ 3. At U=2 it costs two. [A known depth bound](../indexed/DEPTH.md)
gives cost A+2 exactly for every ceiling D ≥ U+2. For D ≤ U there is
an upper bound of U+1. The intermediate case D=U+1 remains open.
Keep `full_port_complete=false` and `proof_acceptance=false`.
The entries below describe previous checkpoints.

---

**Latest checked results.** Start with [the current continuation](../indexed/ADVANCE.md)
and [paired review](../indexed/REPLAY.md). [Named equality](../indexed/CALLS.md)
has a public/declarative correspondence for local arguments and
repeated-name chains. An admitted constant function gives a
counterexample to relying on raw equality or WHNF agreement for
typing. [The new selector proofs](../indexed/LOCK.md) settle the
zero-origin escape cost in every dimension. For a public marker
output total collapse is strictly cheaper to decide adaptively
than numerical collapse. The unrestricted total optimum above
width two is settled for k=0. For positive k the bounds leave a gap
of k queries. Keep
`full_port_complete=false` and `proof_acceptance=false`.
The following notes record earlier checkpoints.

---

**Current results.** Begin with [the continuation](../indexed/ADVANCE.md)
and [paired review](../indexed/REPLAY.md). [Named calls](../indexed/REFERENCE.md)
now connect checker lookup, typing and admission in linked histories.
An admitted, certified chain of transparent identities can exhaust the
local WHNF rounds at every depth fuel. [The spectrum](../indexed/PEAK.md)
has an exact numerical decision cost, a sharp boundary between fixed
and adaptive total-collapse tests, and a larger two-oracle lower bound.
The unrestricted adaptive optimum for total collapse remains open
above width two. Preserve `full_port_complete=false` and
`proof_acceptance=false`. Earlier checkpoints follow.

---

**Current results.** Use [the continuation](../indexed/ADVANCE.md)
and [paired replay guide](../indexed/REPLAY.md). The
[original bottom interpretation](../indexed/BOTTOM.md) has exact
public decisions, [mixed histories](../indexed/HORIZON.md) have an
admission criterion and [bounded equality paths](../indexed/FLIP.md)
have sharp fuel losses. For the marker output,
[the numerical rank decision](../indexed/GUARD-RANK.md) now has
an optimal fixed test against arbitrary input levels. Unrestricted
total collapse still needs work. Keep `full_port_complete=false`
and `proof_acceptance=false`. Historical notes follow.

---

**Earlier research.** Start at [the continuation](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). See the new
[executable arrow-program correspondence](../indexed/ATOM.md),
[dependent cell histories](../indexed/DLEAF.md),
[exact dependent checking costs](../indexed/DEXEC.md),
[adaptive and fixed admission costs](../indexed/GROUP.md) and
[stronger collapse bound](../indexed/MARKER.md). Preserve prior
audits, `full_port_complete=false` and `proof_acceptance=false`.

---


**Latest checkpoint.** Start at [the continuation](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). The earlier tree experiment
now has [corrected all-fuel proofs](../indexed/SHAPE.md), a
[31-fork counterexample](../indexed/SHAPE-ALPHA.md),
[typed histories with the same endpoint](../indexed/SHAPE-HISTORY.md)
and a [sharp admission query threshold](../indexed/SHAPE-AUDIT.md).
See the [optimal split](../indexed/SPLIT.md) for the bounded selector
and collapse question. Keep `full_port_complete=false` and
`proof_acceptance=false`. Previous checkpoints follow.

---

**Current results and next proof.** See [the continuation](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). Start with the checked
[dependent motive](../indexed/MOTIVE-CHECK.md), the
[history counterexample](../indexed/MOTIVE-HISTORY.md) and the
[tree experiment](../indexed/MOTIVE-TREES.md). For selector and
level questions use the [penalty spectrum](../indexed/PENALTY.md),
[collapse costs](../indexed/WINDOW.md) and [sort comparison](../indexed/COMPARISON.md).
Keep `full_port_complete=false` and `proof_acceptance=false`. The
previous checkpoints follow.

---

**Current checkpoint.** See [the next proof targets](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). The [recursive gate
correspondence](../indexed/GATES.md) now includes exact
[executable type checks and theorem admission](../indexed/GATE-CHECK.md)
for the nested Church family. See also [neutral application
headers](../indexed/NEUTRAL-DOMAIN.md), [exact exponential
selector costs](../indexed/SPARSE-OPTIMUM.md) and [joint regularity
and collapse](../indexed/JOINT-TOTAL.md). All collapse statements
here concern declarative worlds. Both `full_port_complete=false` and
`proof_acceptance=false` remain in force. Older instructions follow.

---

**Latest checkpoint.** Follow [the current continuation](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). Read [runtime guards](../indexed/DECISION.md),
[typing](../indexed/DECISION-TYPING.md) and [computed indices](../indexed/SYNC.md).
For the selector spectrum use [zero faces](../indexed/ZERO-FACE.md),
[axis prefixes](../indexed/AXIS-PREFIX.md), [hidden recognition](../indexed/HIDDEN.md)
and [adaptive height](../indexed/HEIGHT.md). The latest admission
invariant covers [domain trees](../indexed/DOMAIN.md). No general
injectivity or full-port acceptance has been established.
`full_port_complete=false` and `proof_acceptance=false`. Older notes follow.

---

**Latest checkpoint.** Start from the [next proofs](../indexed/ADVANCE.md)
and [replay guide](../indexed/REPLAY.md). Read the
[rank-one collapse criterion](../indexed/ORIGIN.md),
[adaptive comparison bounds](../indexed/ADAPTIVE.md),
[mixed active completion](../indexed/COMPLETION.md),
[choice-tree correspondence and typing](../indexed/SWITCH.md) and
[admission after exposing a binder](../indexed/RESUME.md).
Both acceptance flags remain false. The results below are historical.

---

**Current checkpoint.** See the [next proof target](../indexed/ADVANCE.md),
[wrapped arrow paths](../indexed/WRAPPED.md), [mixed recursors and
open indices](../indexed/MIXED.md), [lazy admission](../indexed/LAZY.md)
and [optimal level tests and collapse tables](../indexed/RAYS.md).
Use the [replay guide](../indexed/REPLAY.md) and keep both project
flags false. The older checkpoints below retain their original scope.

---

**Nested checkpoint.** [Public reduction with nested recursors](../indexed/NESTED.md),
[cancellation without index comparisons](../indexed/FAMILY.md),
[beta admission under binders](../indexed/POSITIVE.md) and
[dependent product cancellation](../indexed/PRODUCT.md) are covered in the
[continuation guide](../indexed/ADVANCE.md) and [verification instructions](../indexed/REPLAY.md).
The earlier checkpoints follow.

**Previous checkpoint.** Read [the next proof target](../indexed/ADVANCE.md),
[arrow evaluation](../indexed/IOTARUN.md), [open iota](../indexed/OPENIOTA.md),
[the sharp observation theorem](../indexed/PROBE.md),
[automatic admission](../indexed/AUTO.md) and [replay](../indexed/REPLAY.md).
Earlier checkpoints follow.

**Earlier continuation** — [next questions](../indexed/ADVANCE.md),
[shared levels and sharp bounds](../indexed/SHARED.md),
[Boolean encoding](../indexed/CNF.md),
[executable correspondence](../indexed/CORRESPONDENCE.md) and
[paired recursive checks](../indexed/REPLAY.md). The historical
instructions and open questions below describe the earlier checkpoint.

The research branch is `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. It began at `e865133ac`. No changes
to the LeanPort repository are needed to replay. For the independent
end-to-end project use [the cloud handoff](../../CONTINUE.md). Its flags
remain false. Keep its raw audit inputs separate from this research.

## Re-establish the baseline

1. Read the [scope table](README.md), [proof guide](PROOF.md) and
   [applications](APPLICATIONS.md). Verify the four evidence archives
   using `python3 -B verification/cloud/lean4lean/dependent/review_all.py`
   at the root. The command works offline with only this checkout.
2. Use LeanPort at `5aaf5789ca978a823f2bca76d8882281b61cdf79`. With
   both Git histories available add `--git --lean-root /path/to/lean4lean-to-rocq-hol`.
   This session verified all 65 LeanPort source files by blob ID against
   the pinned recursive GitHub tree and by SHA-256 against the manifests.
3. Use [spectrum/check.py](spectrum/check.py) for a combined isolated
   replay of injectivity and all the elimination results. Use
   [check.py](check.py) for the broader comparison. They overlap.
   Select separate unused destinations. On this worker the respective
   command intervals were about 161 seconds and 687 seconds.
4. For a new proof preserve the historical source hashes. One convenient
   workflow is to create an additional manifest of the transitive imports
   and new files, with a fresh supervised driver and evidence directory.
   Include explicit assumption queries, including the qualified names
   of constants in nested modules. The offline checks validate evidence
   integrity. Only the prover and recursive kernel check validate a new proof.

## Latest research

Start with [the exact selector hierarchy and the promotion
counterexample](../next/README.md), [the current handoff](../next/CONTINUE.md)
and [the cumulative replay](../next/REPLAY.md). The bounded cutoff
question is settled for the two-constructor family. Even all numerical
equations can fail to detect a symbolic difference in general. The
[singleton gate](../next/SINGLETON.md) now has a theorem from
successful direct-head admission to the submitted recursor arity.
The remainder of this document preserves earlier checkpoints.

## Before the graph models

See the [combined replay guide](../REPLAY.md) and [updated open
questions](../bounded/CONTINUE.md). The rank-one case, the reduction
from halting and [the first executable admission comparison](../admission/README.md)
now have separate evidence. The original proposals below remain for
context. Their broader generalizations are still open.

## Highest-value next experiments

**A realistic admission invariant.** `VEnvTraceWF` alone cannot work
by [trace_exact](TraceBoundary.v). Take the actual premises for a
single safe inductive admission and compare them with [Elim.decl](Elimination.v).
Test that this family is ruled out at each positive target. A general
soundness proof must also cover other blocks. Distinct patterns by
themselves do not guarantee distinct inputs to a recursor.
For the next positive result, pick a small data type with elimination
into Type and genuine computational equations. Check if a typed
interpretation can retain the neutral head of a stuck eliminator while
validating the two equations at constructors. The current schedules
only cover rules already derivable at a stage or expressible by the
specified definitions. The existing Eq plus quotient result supplies
sort fields alone. Neither case follows from the initial segment law.

**Update on bounded ranks.** [The rank-one separation](../bounded/README.md)
settles the following question for a motive constantly one. Continue with
[the higher-rank problems](../bounded/CONTINUE.md). The original question
and approaches are retained below.

**The original bounded case.** With motive `Sort 1`, we have a proof
of bottom and a refutation of injectivity. To show that total collapse
still fails, it suffices by [sort_test](collapse/CollapseTest.v) to exclude
one judgment `Sort u : Prop` for a free parameter u. An approach to try is
to merge the low universes in the pointed model while retaining high
sort tags. Check the product case before the rest. Products with a large
domain and positive small fibre can have high rank, while products into
Prop have rank zero. A uniform shift of all levels need not preserve
`imax`. An alternative is to derive the single generic typing and use
`sort_test` in the opposite direction. Neither result is claimed here.

**A Lean implementation.** Start with `VEnv.empty` and the statements
of the four fields. The two new technical ingredients worth porting
first are [typed observations](SepSite.v) and the
[comparison tree interface](StrengthCompare.v). Test them against
open contexts with an assumption of bottom. Keep the original two
depth inputs in the target statement. Before generalizing to `VEnv.WF`,
specify the two unfinished inductive operations in the referenced Lean
source. The Rocq counterexamples are tests for proposed specifications,
not a counterexample to every possible implementation of those operations.
