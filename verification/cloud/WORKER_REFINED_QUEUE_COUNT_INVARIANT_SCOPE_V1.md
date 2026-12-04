# Refined queue/count invariant source slice v1

This package adds `SourceParallelRefinedQueueCore.v` and
`SourceParallelRefinedQueueCountInvariant.v`. Their proof scripts have not
been compiled or kernel-checked. They preserve the existing sixteen-rule
machine, every earlier invariant, and all prior source maps. Proof acceptance,
readiness, execution authorization, and full-port completion remain false.

The main source implements the **exact eleven definitions and nine theorem
interfaces** frozen in `WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md`.
Whitespace-normalized comparison verifies all twenty declarations verbatim;
no invariant field, initialized-endpoint premise, or theorem conclusion has
been changed. The root authorization is
`worker-refined-queue-count-statements-root-design-review-v1.json`, SHA-256
`812e2f5d69495c3508bd1dc9e594892f3881637abe93dfc4573e893147691e14`.
The local interference source and its review remain unchanged.

The complete proposed closure has **1730 modules and 19872 import edges**:
the old 1728-module closure plus only the Core helper and main invariant.
All old rows, source pins, targets, and dependency order remain unchanged.
The queued 628-module promotion/reflag closure is preserved independently.

## Concrete source obligations addressed

The Core helper contains nine proof scripts. It retains exactly shared queue
Valid, queue Quiet, tree modify-only discipline, and finite mutex support.
Each of the sixteen real refined rules is handled explicitly. Physical
queue steps use their actual X.Step projection; idle operations keep their
actual Returned-local and Allowed guards; held entry uses its actual
HE.Ready Returned local. No TaskFit or ordinary ambient Valid premise is
added to this helper.

The main module contains 37 proof scripts. Its authoritative TaskFit
distinguishes every new idle phase, ordinary legacy Pop callers, other legacy
actors, and absent tasks. Protected active=None/no-transaction facts occur
only in held phases. HeldRead retains exact wanted local, ownership,
Coherent, the physical **count** reply, and a distinct physical **outer stop**
false reply. Sleeping/reacquiring actors may coexist with another queue
transaction, and UnlockBegin does not require false stop because the true
branch also reaches it.

`held_owner`/`held_unique` derive ownership and uniqueness from actual shared
mutex validity. `held_invariant` and `selected_read` then derive
L.OtherProtocol through the complete task relation. A second exceptional
reader is excluded by ownership; other active callers are ordinary legacy
Pop callers. `locked_ambient` reconstructs ordinary active protocol at a
returned locked owner; it does not assume ambient Valid during a held read.

BasicFrame and ActorFrame are concrete field-equality helpers, not execution
constructors. They distinguish the active/transaction/mutex/local fields
from the count value/reply and the separate outer stop thread. The generic
task transport theorem is instantiated by actual field/setter facts in each
of the sixteen cases; it is not a caller-supplied callback in R.Step.

* Real acquire/reacquire derive Held/owner/inactivity/transaction exclusion
  using the unchanged local acquisition theorem.
* Genuine count dispatch/invoke/finish and explicit resume use the existing
  L.Step and local coherence/Retained proofs. Non-Pending local steps frame
  every other actor's count reply using the actual invocation's thread frame.
* Count ticks use actual tick/observe. The existing general
  `SourceDeferredRawFrames.count_observed` preserves active; the concrete
  raw setter preserves transaction. The held-reader case separately uses
  the local same-phase refresh proof to preserve whole-control/value
  coherence and physical count reply.
* Outer stop calls/ticks are framed with the actual typed-reference thread
  equations. In the selected stop-tick case the proof analyzes its actual
  StopPending task, which is non-HeldCount. It does not infer a task PC from
  the weaker HeldRead predicate: such a predicate can coincidentally hold
  for a returned protected local. Other actors use their explicit inequality
  to obtain invoke_other/tick_other.
* Held entry uses the real false-stop reply from HE.Ready and changes the
  selected queue local. It remains an HE extended-runtime entry, not an old
  C.Step or a stutter. Subsequent real queue/mutex setters preserve the outer
  stop field separately from the queue-only count Retained predicate.
* Zero wait/nonzero unlock preserve the exact physical controls and phase
  resources. Actual wait produces Sleeping; actual unlock produces Released
  and the real refined Legacy StopBegin. No old W recurrence is inferred.

Initialization consumes the unchanged actual old W.Runs from W.initial.
B.tracked_reachable retains its original Future/spawn reasoning, including
the allocation proof for a previously absent actor. B.protocol_reachable
covers every caller; CP.returned derives Free for every non-Pop and absent
queue local. The ordinary physical theorem supplies Core. All fifteen old
worker PCs are inspected, with only PopRunning exempt from Returned/Free.
No extra output state invariant, native allocation assumption, or endpoint
equivalence is introduced.

`initialized_history` composes that prefix with the separately named actual
R.Runs and concludes only this invariant. `done_read_facts` derives current
staged count, physical retained count, false-stop reply, protected resources,
and tree size for an actual selected DoneRead PC. It does not assume those
values/resources as endpoint premises or assert eventual reachability of
that PC.

## Remaining scope and validation

All statements remain source proposals until actual elaboration and recursive
kernel/assumption audits pass. The preparation performs source-only lexical,
declaration-comparison, dependency-parser, and byte-preservation checks. No
proof tools, lock, or active Main execution evidence are accessed.

This is one concrete safety slice over the unchanged current sixteen rules.
It does not add notification providers, wake-all task updates, missing legacy
pop/cursor/record/install rules, main/spawn integration, constructive holder
schedules, fairness, termination, native reference/thread identity, or a
completed worker/checker correspondence. The old Entry/Runs-to-C.Step gap is
still explicitly excluded. Exact literal legacy Pop residual shape remains
open; CP.Valid is not represented as that stronger correspondence.

The separate stop-reference invariant is not weakened or replaced. Its
availability/Good history may later be combined with this relation, but this
package does not claim full all-actor worker/resource closure or end-to-end
verification.
