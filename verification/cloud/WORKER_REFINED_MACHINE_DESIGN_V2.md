# Proposed integrated worker and nextReady machine

Design only; no implementation or proof execution. The original
`SourceParallelWorkerClaimMachine` (`W`) and every active or queued source
remain unchanged. The immediate objective is a source-selected global
execution relation for finite `nextReady` prefixes in the existing common
runtime. Full worker installation, commit, drain and native concurrency remain
separate until their own control interfaces are integrated.

## Representation and operational boundary

Introduce a separately named `SourceParallelWorkerRefinedMachine` with one
common runtime, one origin ledger/drain/main state, and an actor-indexed table
of **refined tasks**. A refined task retains its exact origin, statistics and
cursor arguments. Its control is either a legacy `W.WorkerPC` or a detailed
idle-search phase: lock request/acquire, locked stop invocation/pending/reply,
held-count `L.Phase`, decision, sleeping, reacquiring, post-wait unlock.

There is one authoritative refined control table. A `legacy_view` maps its
legacy phases identically and its new idle phases to the old `WaitBoundary`
anchor, producing a `W.State` for existing operation definitions and restricted
old-step reuse. This view is not a proof that refined execution is a `W.Runs`.
Existing initialized old histories embed with all task controls marked legacy.

A new actual unlock transition changes the refined task to **legacy
`W.StopBegin timing low high`**, while executing the concrete mutex unlock in
the common runtime. Subsequent stop-invoke/tick/reply transitions can reuse the
old operations on the resulting view because their real PC prerequisites now
hold. The unlock/rejoin itself is a new refined transition, never an invented
old `W.Step` from `WaitBoundary`. False stop returns to the real pop control;
true stop selects existing `W.Returning` control, retaining the statistics. This closes the control cycle in
the new machine instead of accumulating overlays with an unchanged old PC.

Do not add a constructor whose premise is a completed `nextReady` call, a
generic caller trace, an endpoint equivalence or an unspecified callback.
Each constructor selects a primitive or an explicit source-local control
operation. Existing local completion results are used to **construct finite
traces** of these constructors afterwards.

## Literal source coverage

The anchor remains upstream `ParInstall.lean` at commit
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`, SHA256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787`.

| Source interval | Reusable constructive material | Integration required |
| --- | --- | --- |
| 552 fresh stop read | `S.selected_complete` for initialized old prefixes; generic actual `G.complete`; recurrent-stop source candidate | Authorize all stop holders with refined PCs; dispatch actual tick actor; consume only newly retained reply. |
| 553 `popDeferred` | Old pop entry/primitive/reply and queue progress | Preserve refined foreign controls; derive pop readiness in the new global invariant. |
| 554–556 local/fresh cursor claim | Old selected cursor operations and phase-sensitive `WorkerCursorAlignment` | Keep in-flight release-time block updates; do not assume constant outer/block equality or `lo <= hi` after saturation. |
| 557–559 per-record `decCount`, return/recur | Old counter-array and `W.CountWaiting` operations | Rejoin actual stop control on false; retain exact key/lo/hi. This counter is distinct from shared `deferredN`. |
| 561–562 request/acquire and locked stop | Source-reviewed `E` operations and actual acquisition-derived resources | New task control selects them; construct request availability, retain conditional acquisition, and cover true-stop short-circuit unlock. |
| 562 held `deferredN.get` | Source-reviewed `L/F/V` entry/body/value facts | Add an authorized held-read residual-entry rule; lift body microsteps and preserve the richer global invariant. |
| 562–564 zero wait / nonzero unlock | Source-reviewed `D` decision, actual wait/release primitive | Retained count selects the action. Track protected current-value coherence through legal foreign steps, without a static stale-reply assumption. |
| 563 wait return | Source-reviewed `Z` notification/reacquire/unlock interval | Derive notifier authorization, synchronize every affected waiter control, and retain explicit successful acquisition conditions. |
| 565 recur | Source-reviewed recurrent-stop interval | New refined unlock/rejoin changes actual refined control to the next fresh stop call. No old `W.Runs` recurrence claim. |

The locked-stop true branch and nonzero-count unlocked branch also recur; a
design that only integrates the zero-count sleeping path is incomplete for
literal `nextReady`.

## The held-read entry is a real new control transition

`E.branch false` installs `IdleRead.enter` and therefore changes the nested
caller queue-local residual. It cannot be labeled a common-caller stutter or
an ordinary `Free` queue entry. The proposed refined rule requires the exact
locked-stop task phase, its actual retained false reply, a returned queue
local, held mutex, and no active transaction. The latter resources must be
derived from the preceding real acquire and preserved operations.

Give this rule an explicit extended operational interpretation for selecting
the held read program. Prove its raw/shared-reference frame, publication-record
frame, pending-call frame, selected residual and other-actor control frame.
Existing `IdleRead.valid/quiet`, `L.entered`, and
`SourcePromiseCallerLockedRead` provide reusable facts, but not the missing
global source-selection theorem. The older `RuntimeReadMachine.locked_read`
is an extended whole-call interface, not a proof of an old `C.Step` at entry.
For microstep interleaving, define and prove a corresponding explicit entry
rule in a separately named runtime relation; embed the old caller primitives
unchanged. Afterwards derive the whole-call projection from selected body
execution, rather than using a completed body as an execution constructor.

The exact seven-target scope boundary is recorded separately in
`WORKER_HELD_ENTRY_PHYSICAL_SCOPE_AUDIT_V1.md` and its source-hashed JSON audit.

## Required global invariant

1. **Allocation and control ownership.** Preserve exact origins, fresh spawn
   domains, actor `0` versus worker `S lane` separation, main/drain structure,
   and one authoritative control per allocated actor. Old allocation lemmas
   establish initialization; new transitions must preserve this relation.
2. **Shared physical resources.** Retain `Q.Valid`, `Q.Quiet`, tree modify-only
   discipline, finite mutex domain, raw deferred transaction invariants,
   publication records and pending-record ownership. At held-read interior
   phases use a new, explicitly phase-indexed conjunction: the selected reader
   has exact `L.wanted` local control and `L` resources; other active actors
   retain the ordinary caller protocol. Blanket `A.Valid` is too strong while
   the held reader is active. Recover the original full protocol when the
   reader returns. This is a new stronger description of the exceptional
   phase, not a changed definition of any old invariant.
3. **Stop call correspondence.** Pending stop PCs have the exact `Get`
   request/phase fit; outside pending PCs derive `G.Available`. Both ordinary
   and locked/recurrent stop calls belong to this classifier. The old
   `S.Tracked` sees only `W.StopWaiting` and cannot serve unchanged globally.
   Real stop writers require their own source-linked writer PC; generic
   `C.stopping` does not authorize one.
4. **Queue/count correspondence.** Each active queue residual belongs to its
   actual refined task phase. Shared deferred-count tick owners are legacy
   `PopRunning`/other source-selected queue calls or held `PendingRead`, not
   per-record `W.CountWaiting`. Use `Q.Quiet` and exact local correspondence
   to identify the real pending owner. A unique held reader follows from
   mutex ownership; preserve its history-derived reply coherence and
   transaction/permit absence across permitted foreign operations.
5. **Cursor and reply freshness.** Preserve the existing phase-sensitive
   cursor alignment, not a permanent equality while ModifyGet is in flight.
   Retained stop/count replies belong to the most recent selected invocation.
   Count/current-state equality is proved only over the protected legal
   history; no arbitrary interference equality is admitted.
6. **Wait controls and physical mutex phases.** Exact Sleeping/Reacquiring
   control must track actual notifications. `notify_all` changes every
   sleeping physical thread; `notify_one` may change another worker. Update
   all affected refined tags from the same concrete notification event, or
   deliberately model a waiting phase with a proved local wake-observation
   step. Do not use awake-observer frame lemmas for sleepers.

## Foreign steps and scheduling

Give execution labels both the actor actually executing a primitive and its
source operation. A selected reader's `tick caller` in a local lemma is not
itself authorization for `caller`'s outer PC. Derive that authorization from
the new global invariant, then perform the real actor-labelled transition.
Reuse `invoke_other`, `tick_other`, queue-local/record frames, and the existing
phase-sensitive invariants for their precise domains.

Legacy-step reuse requires the selected actor's refined phase to be legacy
and its view to meet the exact old PC. It must also decode any notification
effect on other refined waiters. `QueueActorMutexOther.phase` requires the
observer not be Sleeping; a blanket unchanged-other-control argument fails
for actual notification tails.

Notifications must arise from real source control: `release`'s finite
`notifyOne` tail (510–515), `deferRecord` (651–655), or `stopWorkers`'
set/lock/unlock/notifyAll sequence (692–695). A main-thread or installer
interface may be integrated incrementally, but it must carry explicit
source-selected control and each actual primitive. An arbitrary notifier
callback is not a closed whole-worker execution proof. Preserve actor and
reference identity when composing these interfaces.

Constructive progress should first prove finite schedules conditional on
actual resource availability, without fairness. Existing stop Get and held
count progress can construct bounded steps once every chosen holder has an
authorized refined PC. Unlock is derivable under the held/no-transaction
invariant. Acquiring a contended lock additionally requires a source-authorized
finite path for its current owner to release; `owner=None` cannot be silently
assumed. Notification occurrence and successful reacquisition remain explicit
until their source providers and schedules are proved. No finite-prefix proof
establishes termination of the partial recursive loop.

## Suggested construction order

1. Define only the new state/control view, exact primitive rules, and explicit
   held-entry runtime relation. Prove old-prefix embedding, same-reference
   setters, and one-step physical/source-control projections. Add all literal
   nextReady branch rules, including locked-stop true and count nonzero.
2. Prove initialization and preservation of the full phase-indexed invariant
   for actor-labelled mixed steps. Prioritize foreign stop/count ownership,
   held-entry safety, notification-wide control updates and pending-record
   frames. This is the essential missing work; local overlay kernels do not
   imply it.
3. Reconstruct bounded stop/count/decision intervals and a finite nextReady
   cycle from actual refined transitions. Compose finite recursive prefixes
   and derive the literal `NextReadyTrace`; do not assume completed calls.
4. Separately integrate source-authorized release/defer/stop providers and
   worker install/return/main/drain controls. Only their combined invariant and
   final correspondences can support full worker execution acceptance.

The next implementable milestone is steps 1–2 for the held-entry and first
stop/count path, with a separately reviewed global invariant. This design is
not authorization to implement. All proof acceptance and full-port completion
flags remain false.
