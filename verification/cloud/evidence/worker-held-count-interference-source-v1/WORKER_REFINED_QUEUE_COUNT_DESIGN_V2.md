# Refined worker queue/count invariant: source-only design v2

This is a proposal over the **unchanged sixteen rules** of
`SourceParallelWorkerRefinedFoundation`, not a proof implementation or an
execution result. `proof_acceptance`, `ready`, and `full_port_complete` remain
false. No compiler, coqdep, kernel, proof lock, or active Main evidence is used.
The accompanying `worker-refined-queue-count-design-v2.json` binds the exact
source files and declaration locations on which this proposal depends.


Revision v2 makes the foreign-request lemma's Returned-local guard explicit
and distinguishes the PendingRead-only L.tick constructor from L.one and
V.coherent_one, which cover any genuine L.Step. The frozen v1 design remains
preserved. No proof-source statement, machine rule, or existing invariant is
changed by these design clarifications.

The proposed next step is a small additive count-refresh/authorization module,
followed by a separately reviewed all-actor queue/count invariant. Neither step
changes the foundation, held-entry runtime, stop invariant, or any earlier
source map. The existing held-entry scope exclusion remains: `IdleRead.enter`
is represented by `HE.held_entry`, not by an old `C.Step`, a stutter, or an old
`W.Step` leaving `WaitBoundary`.

## Names and exact control boundary

Here `R` is the refined foundation, `W` the old worker machine, `B` its queue
mutex availability module, `Q` queue actor state, `X` queue actor execution,
`L` held-read phases, `V` held-read value, `CP` per-caller mutex protocol, `AP`
active caller protocol, `AM` ambient queue execution, `Raw` raw deferred state,
`N` paired deferred references, `K` deferred lock state, and `M` the mutex.
`T` and `H` denote typed reference protocol and history. Payloads are the exact
existing `R.Packet`; all hash/base/gate/declarations/jobs parameters remain.

The relevant upstream order is `ParInstall.lean` lines 561–565: acquire the
mutex; read stop; conditionally read deferred count; wait only on the false
stop/zero count branch; unlock; recurse. The earlier count observed by
`popDeferred` is a different call. Old `W.CountWaiting` ticks a per-record
counter, not the deferred-count reference. The source anchor is the existing
upstream commit `e3fd221f1e43826653e210ff725fb2cc3e0d93f0` and file SHA-256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787`.

The current `R.count_tick` selects the **actual reference actor** from its task:
either `Legacy (W.PopRunning ...)` or `Idle ... (HeldCount PendingRead)`. The
legacy classifier alone says nothing about that actor's pending queue local.
The design below derives the missing local/request linkage from shared
validity, quietness, and the successful physical tick. It does not add a
blanket foreign-tick constructor or replace the actor by a chosen reader.

## Proposed state relation

Use `q = R.queue s`. Keep `Q.Valid ... q` and `Q.Quiet q` globally. Also retain
the existing `TreeModifyOnly.Only (X.raw q)` and finite-mutex support as
separate physical fields, so ordinary ambient validity can be reconstructed
when its active-caller protocol is actually available. Do **not** retain
`AM.Valid ... q` as an unconditional field: the selected held read deliberately
does not obey the ordinary Free-only count-read grammar.

For every actor, relate the authoritative `R.tasks` entry to the **actual**
`Q.actors q actor`, not only to the computed legacy PC. `Returned actor q`
means `exists answer, Q.actors q actor = Q.Ready (Return answer)`; `Free` means
the actual mutex thread is `Idle` or `Released`.

| Task/phase | Queue local | Mutex phase and protected facts |
| --- | --- | --- |
| No task | `Returned` | `Free` |
| `Legacy pc`, except `PopRunning` | `Returned` | `Free` |
| `Legacy (PopRunning ...)` | Existing `CP.Valid actor q` | Its actual ordinary grammar/phase relation; no invented exact pop residual |
| `Idle ... LockBegin` | `Returned` | `Free` |
| `Idle ... LockPending` | `Returned` | `Acquiring` |
| `Idle ... LockedStopBegin` / `LockedStopPending` | `Returned` | `Held`, raw transaction `None`, staged active actor `None` |
| `Idle ... (HeldCount phase)` | Exactly `L.wanted phase` | `Held`, raw transaction `None`, staged active actor `None`, plus the value/reply facts below |
| `Idle ... UnlockBegin` | `Returned` | `Held`, raw transaction `None`, staged active actor `None` |
| `Idle ... Sleeping` | `Returned` | `Sleeping` |
| `Idle ... Reacquiring` | `Returned` | `Reacquiring` |

`active=None` and no transaction are required **only in protected held
phases**. Another worker may legitimately own an active transaction while this
actor is at LockBegin, LockPending, Sleeping, or Reacquiring. Conversely, mere
mutex Held does not imply inactivity: an ordinary PopRunning actor can hold
the mutex for an active queue transaction.

At every HeldCount phase carry `V.Coherent (L.mkState q phase)`:

* ReadyRead and DispatchRead impose no current-value equality. The old
  retained reply may be stale.
* PendingRead requires every retained `Returned (inl n)` for this actor to
  equal the current staged count.
* ResumeRead n and DoneRead n require `n` equal the current staged count.

For constructive reply guards, strengthen this with an explicit physical
retention field at ResumeRead n and DoneRead n:
`T.threads (L.ref q) actor = T.Returned (inl n)`. This is established by the
**actual resume premise**, framed by finish, and maintained under foreign
operations. `L.Invariant` at DoneRead and `V.Coherent` alone do not provide
this equality. Also retain the actual false stop reply throughout HeldCount,
obtained from `HE.Ready` at entry and framed under actor-authorized stop steps.
Do not require it at every UnlockBegin: the true-stop branch also reaches
UnlockBegin. These are proposed history-established fields, not extra
endpoint premises on a completion theorem.

The legacy PopRunning clause intentionally does not claim an exact residual
of `CallEntry.Pop`. `B.Tracked` gives no such residual characterization. For
the current sixteen-rule slice, the local pending-state derivation below is
enough to authorize its only legacy queue operation, an actual count tick.
Adding arbitrary legacy pop commands later requires a separate literal
pop-residual/source-control relation; ordinary `CP.Valid` alone must not be
advertised as that stronger result.

## Old-prefix initialization: all fifteen worker PCs checked

`B.expected` is true exactly at PopRunning. `B.tracked_reachable` proves the
returned local for every other PC **and absent task**, using the actual old
initialized history. `B.protocol_reachable` gives `CP.Valid` for every actor;
`CP.returned` then derives Free for the returned actors. `W.initialized_scheduler`
supplies shared validity, quietness, active protocol, tree-only discipline,
and finite mutex support. `R.embedded_view_at` and the computed common runtime
transport these facts pointwise, without a task-function equality axiom.
No Idle phase exists in an embedding, so the protected/value clauses are
initially vacuous. This is a proposed derivation, not a newly checked theorem.

The exact old-PC inventory is Loop, TakeBegin, TakeWaiting, TakeReply,
StopBegin, StopWaiting, PopBoundary, PopRunning, CursorBoundary,
CursorWaiting, CursorSelected, CountWaiting, WaitBoundary, InstallBoundary,
Returning. Only PopRunning is exempt. The full 24-constructor
`B.tracked_step` proof was inspected, including the cases most easily
confused with queue activity:

* Record claim/tick use `B.record_frame`, derived from the actual concrete
  record operation. Record reply/consume keep the queue actors unchanged.
  Thus TakeBegin/TakeWaiting/TakeReply have returned **queue** locals while
  their separate record caller may be pending.
* Cursor invocation/tick, cursor take/saturation, and per-record counter
  tick/reply use their concrete scheduler setters, which retain the queue
  actor table. CursorWaiting and CountWaiting are therefore included.
* Pop entry and its selected primitives use `updated_running`; actual pop
  return consumes the exact returned queue control and uses
  `updated_returned` before moving to TakeBegin/CursorBoundary.
* Spawn uses the existing `Future` allocation invariant to show the new actor
  was absent, then `updated_same`. This side condition is not dropped merely
  because some other stop-only invariant did not need it.

Initialization of this relation should consume one actual old `W.Runs` from
`W.initial`, not an arbitrary legacy-view state or a supplied final queue
invariant.

## Candidate small additive lemmas, before the full invariant

The following are **proposed statements**, not newly proved results. Names are
provisional; notation abbreviates the existing parameters only.

1. **Successful tick identifies the count caller.** From `Q.Quiet q` and
   `T.tick ticker (L.ref q) = Some (raw,event)`, derive
   `(exists next, Q.actors q ticker = Q.Reading (CountRead.Pending next)) \/`
   `(exists op next, Q.actors q ticker = Q.Counting (CountModify.Pending op next))`.
   Inspect every `Q.Local` and Running/Pending control. Every excluded case
   makes the actor's count phase Quiet by `ActorQuiet.CountReady` and
   `CallerQuiet.Read/Count`; `TypedRefQuiet.no_tick` contradicts success.
   No whole-machine invariant is needed for this local fact.

2. **The request kind follows the actual pending local.** Add `Q.Valid ... q`
   to the first lemma. The Reading case yields `Await.Fits Get` and the
   Counting case yields `Await.Fits (Modify (CountModify.callback op))`, by
   the exact existing caller `Valid` definitions. Combining these results
   with a source-selected `R.count_tick` and the proposed task/local relation
   identifies either the exact HeldCount PendingRead/Get local or a legacy
   PopRunning pending count operation. It excludes absent/non-Pop legacy and
   every other refined idle phase. With a protected held actor present,
   `Safe None` also rules out a successfully ticking Modify case; Returned
   modify replies are quiet, so they are not a counterexample to that claim.

3. **Acquisition derives transaction exclusion.** From `Q.Valid ... q` and
   the actual `M.acquire actor (L.mutex q) = Some acquired`, derive the old
   owner is None, new owner Some actor, new thread Held, and both
   `K.active (N.control (X.raw q)) = None` and
   `Raw.transaction (Q.shared q) = None`. Use `Q.shared_valid`,
   `IdleMutexFacts.acquired`, and `before_acquire`. The real mutex setter
   preserves transaction and staged active fields. No unowned-mutex,
   count-zero, or final-invariant premise is introduced.

4. **Protected state has no count writer.** From raw shared validity and
   derived active None, obtain `count_permit=None`, hence
   `SingleWriter.Safe nat unit None (L.ref q)`, and existing `T.Good` for the
   staged count. This general form is useful at LockedStop and UnlockBegin,
   where `V.no_writer` cannot be invoked because there is no selected
   `L.Invariant`. At HeldCount the existing `V.no_writer` proves exactly the
   needed Safe fact. This excludes WaitingModify, HeldModify, and WaitingSwap;
   it does **not** assert the physical cell is Some, or no readers exist.

5. **Phase-independent count refresh, with real tick and observation.** For
   arbitrary selected reader `reader`, phase `phase`, and actual ticker
   `ticker`, assume exactly:

   ```text
   L.Invariant ... reader (L.mkState q phase)
   V.Coherent reader (L.mkState q phase)
   T.tick ticker (L.ref q) = Some (raw,event)
   N.observe_count (X.raw q) raw event = Some next
   q' := X.refresh q next
   ```

   Conclude `L.Invariant ... reader (L.mkState q' phase)` and its Coherent,
   `V.value q' = V.value q`, every queue local unchanged, mutex/transaction/
   routing/tree unchanged, `N.control next = N.control (X.raw q)`, and
   `L.ref q' = raw`. The invariant premises already give shared validity,
   quietness, exact selected local, Held, noTxn, and ordinary protocol for
   other active actors; the actual tick/observe are indispensable. There is
   no claim that the phase is PendingRead or that the refresh is an `L.Step`.
   The lemma does not need `ticker<>reader`: successful self-ticks outside
   PendingRead are excluded separately by quietness, and the PendingRead
   self case is handled by actual reply-event reasoning.

   The proof route is `X.count_refresh`, direct unchanged-locals definitions,
   `MutexProjection.count_observed`, the raw setter's transaction/routing
   frames, and `CP.count_refresh` for other active actors. Use `V.read_event`
   (whose domain is any `L.Invariant`) and `V.observed_control` to frame the
   **whole staged control**, which in particular fixes its count and tree.
   Destruct phase for Coherent. Ready/Dispatch are True; Resume/Done use the
   value frame; Pending uses `ReplyEvent.tick`: either the same reply was
   already retained, an actual Read released it, or a Swap did. Old replies
   use the prior Coherent field; Read uses the derived ReadEvent equality;
   Swap is impossible under Safe None. `V.coherent_one` is **not** applied
   here unless there is independently an actual `L.Step`.

6. **Reply and foreign-operation frames.** Add the proposed retained-reply
   field to the premises of lemma 5 and transport it. For Resume/Done a self
   tick contradicts the retained phase; otherwise `tick_other` retains the
   exact physical reply. The stop reference is unchanged by count refresh.
   For a different actor's actual mutex request, require **all three** source
   guards explicitly: `requester<>reader`,
   `Q.actors q requester = Q.Ready (Return previous)`, and
   `M.begin requester (L.mutex q) = Some requested`. These are the selected
   `R.request` operation with the actor distinction, not an arbitrary raw
   begin. Use the real mutex setter, `MutexCallerFrames.requested`, unchanged
   references/locals/transaction, `IdleMutex.preserved`, and `CP`'s
   other-actor rebase to transport the held invariant, Coherent, and retained
   replies. The Returned premise is necessary: a successful raw begin at an
   ordinary active `Ready (Lock ...)` local can change its mutex to Acquiring
   without advancing that local, breaking its CP.Valid and hence the held
   reader's OtherProtocol. Do not use `AM.one` with a fabricated global
   AM.Valid during a held read.

These six items are the first reviewable implementation scope. Their local
guards are explicit; source scheduling authorization remains a separate
derived result. In particular lemma 5 is a physical preservation fact and
does not authorize an arbitrary caller's tick in the refined machine.

## Uniqueness, entry, and sixteen-rule preservation obligations

Shared validity gives `M.Valid`. Two Held actors imply the same `Some actor`
owner, so there is at most one exceptional held reader. This also forbids a
different LockedStop/Unlock owner while a held reader exists. Therefore the
task relation supplies `L.OtherProtocol`: non-Pop/non-Held callers are
returned, legacy Pop has CP.Valid, and any second HeldCount actor must be
the selected one. At entry from LockedStopPending, no different exceptional
reader can coexist; all active actors consequently obey AP.Valid. Together
with the physical fields this reconstructs AM.Valid **at that entry**, then
uses actual `HE.Ready`/`L.entered` to construct the exact ReadyRead state.
Coherent and the conditional count-retention clause start vacuously; the
actual false stop reply is retained. No completed count call is assumed.

| Frozen rule(s) | Required preservation argument |
| --- | --- |
| wait_entry | Old WaitBoundary Returned/Free becomes LockBegin; physical state identical. |
| request | Actual begin establishes Acquiring. Other locals/references unchanged; explicit other-thread mutex frames retain every phase, including Sleeping. |
| acquire / reacquire | Derive protected noTxn/active None from actual acquire. A pre-existing different held reader makes acquire impossible because its owner is Some, so no such read is silently invalidated. |
| locked_invoke / stop_tick | Queue exactly unchanged. For HeldCount false-stop retention, the source tick/invoke actor cannot be that HeldCount actor; use actual task discrimination and typed-ref other-thread frames. |
| locked_true | Physical state unchanged; returned queue local and protected resources transfer to UnlockBegin. No false-stop claim is attached to this phase. |
| held_entry | Real HE entry changes selected queue local to wanted ReadyRead. Uniqueness excludes another exception; ordinary protocol applies only to other active actors. |
| read_local | With phase not PendingRead, inspect actual L.Step: dispatch, Get invocation, or finish. Use L.one/V.coherent_one only on that real step. Invocation clears stale reply; resume is handled by its own rule. |
| read_resume | Construct the exact L.resume from its genuine local/reply guards, then use L.one/V.coherent_one and establish physical retention for ResumeRead. |
| count_tick | Derive actual pending owner/request linkage; use lemma 5 at any selected held-reader phase, not just PendingRead. Without a protected actor, retain ordinary shared validity/protocol even if the tick advances a writer transaction. |
| zero_wait | Coherent DoneRead 0 derives current staged count zero; inactive agreement gives tree size zero. Actual retained stop/count fields and ownership provide the literal wait guard. Actual M.wait establishes Sleeping. |
| nonzero_unlock | Coherent DoneRead n and n<>0 derive nonzero current staged count. Transfer returned local and protected facts to UnlockBegin. |
| unlock | Actual M.unlock yields Released and the real refined task becomes Legacy StopBegin; all other tasks/locals are framed. No old W.Step recurrence is inferred. |
| recurrent_invoke / recurrent_reply | Queue unchanged; returned/free legacy relation is preserved at StopWaiting and then Returning/PopBoundary. |

A different actor's actual acquire/wait/unlock cannot succeed while a reader
owns the mutex; prove this from `M.Valid`, the exact primitive owner checks,
and task distinctness. Requests can succeed and need the explicit frame.
At DoneRead the selected queue local is `Ready (Return ...)`; its AP.Active
premise is false, so `L.returned_protocol` restores the ordinary all-active
protocol before actual wait/unlock. This is not a claim that CP.Valid held
for that selected actor during the read.

## Obstacles and acceptance limits

The following work is still required before asserting even this queue/count
invariant, independently of later kernel checking:

* Prove the phase-independent refresh and explicit mutex frames. L.tick has
  a PendingRead source phase; L.one and V.coherent_one apply to any genuine
  L.Step. None discharges an arbitrary mixed R.count_tick merely by renaming
  the selected reader's state.
* Prove actual count-owner/local/request linkage. Coarse CountPending and
  P.Good by themselves are insufficient. Quietness and successful physical
  tick provide the missing exclusion of nonpending locals.
* Carry history-derived Coherent **and** physical retention. A static
  DoneRead n, L.Invariant and retained n can coexist with a different staged
  count; neither that stale endpoint nor a physical Some-cell assumption is
  an acceptable substitute for the invocation/observation proof.
* Preserve the physical tree-only/finite fields separately. `AM.Valid` can
  be recovered only where the selected local/ownership analysis actually
  establishes all-active protocol. Legacy Pop residual shape remains a
  separate stronger source correspondence before legacy commands are added.
* Prove all per-task cases for all sixteen rules, including absent actors;
  pointwise task updates and concrete field setters should supply the
  needed frames. Exact helper statements and tactic elaboration remain open.

The proposed result would be a safety relation on the current refined
machine and freshness of this held count interval. It would not supply a
constructive schedule for a blocked holder, fairness, termination, native
reference/thread identity, full worker recurrence, notification providers,
main/spawn integration, installation/commit/drain completion, or a final
checker correspondence. The old Entry/Runs-to-C.Step gap remains explicitly
scoped even if this new extended-runtime slice is later proved.

Notification rules are absent. If a later source-selected notifyAll is
introduced, all affected Sleeping controls must be updated consistently or
an explicit wake-observation phase must be proved; the current other-task
frame cannot simply be reused. Reacquiring in an arbitrary initial refined
state does not establish a notification path from an embedded old prefix.
No source implementation or launch is authorized by this design file.
