# Refined scheduler notification providers: source design V1

This is a source audit and a proposed construction order, not an implementation or proof acceptance. The sixteen rules in `SourceParallelWorkerRefinedFoundation`, its stop invariant, and its queue/count invariant remain unchanged. Their source-only status remains explicit. No compiler, kernel, coqdep, proof lock, active Main output, or native artifact was used. `full_port_complete=false`.

## Exact upstream providers and resource identity

The pinned source is `ConLeche/Driver/ParInstall.lean` at upstream commit `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`. The accompanying JSON pins the complete file and the cited source ranges.

| Source operation | Actual predecessor and selection | Notification and continuation |
| --- | --- | --- |
| `release`, lines 498–516 | Decrement each dependency and collect actual zero replies. Only a nonempty tail after the retained first element enters lock → insert all `rest` → add `rest.size` → unlock. | Line 515 calls `sc.cv.notifyOne` once per element of `rest`; the first element is retained for the installer. Empty and singleton `newly` perform no notification. |
| `deferRecord`, lines 650–655 | Lock → insert the selected key → add one → unlock. Its caller at lines 783–785 is the commit self-install branch, after `installTimed`, `selfStats.set`, and an actual `Some d` result. | One `sc.cv.notifyOne`, then return to the commit counters/timing continuation. |
| `stopWorkers`, lines 691–698 | Actual `sh.sched.stop.set true` → scheduler lock → scheduler unlock. The normal caller is line 1049 after commit result and report registration; the exception caller is lines 1020–1022. | Line 695 calls `sh.sched.cv.notifyAll`; the optional promise cleanup follows it. Neither waiting for nor joining all workers occurs here. |
| `installAndPublish`, lines 641–645 | Actual `commitWait.get` reply equals `k+1`, then `commitLock.lock` and `commitLock.unlock`. | `commitCv.notifyOne` at line 644 is a **different resource**. It does not wake scheduler `nextReady` waiters. |

The scheduler wait is `sc.cv.wait sc.lock` at line 563. All three scheduler providers use that same `Sched.cv` field and scheduler lock. Construction at lines 982–990 creates one scheduler pair and a separate `Shared.commitLock`/`Shared.commitCv` pair; workers receive the same `sh` through the actual spawn source. These are field/object correspondence facts, not a theorem about native addresses or native condition-variable implementations.

The abstract scheduler mutex/condition state is `R.mutex`, through `R.queue`, `SourceParallelInstallBody.scheduler`, and the deferred raw control's mutex. The commit handshake uses `SourceParallelInstallBody.mutex`, a separate field next to `scheduler` and `waiting`. `SourcePromiseSignalInstruction.scheduler` proves that each commit-signal instruction leaves the scheduler state unchanged. `SourcePromiseFineSchedulerExecution.scheduled` and `.locked` expose the separate setters. A same-named `SourceSchedulerMutex.State` type does not identify these two objects.

The source-origin ledger retains `Body.shared` and the worker's source arguments. Transport lemmas can preserve that ledger verbatim. A future provider-source correspondence must still link its actual shared-object descriptor to the enclosing initialized origin history; the queue invariant alone does not establish native shared-object identity.

## What the present machine can and cannot select

`R.PC` has only `Legacy W.WorkerPC` and the eight `IdlePC` forms. The old worker's last installer control is `InstallBoundary`; neither it nor `R` contains `InstallRunning`, publication, release, or a notification-tail PC. `R.mainPC` is the spawn-prefix type ending at `CommitReady`, and every existing refined rule preserves it. The old worker machine itself stops its spawn path at `RegisterDrain`; the broader `SourceParallelInstallSpawnPrefix` source supplies later prefix control, but that is not an existing refined-main transition.

Consequently no existing `R.Step` can reach a source-selected scheduler notification. Its `Reacquiring` case is a physical continuation after a wake, not a proof that a wake provider is reachable. Adding `M.wake`, `M.notify_all`, `AM.Step`, or a completed stop/defer/install call as a new unconditional refined rule would not close this gap.

Actor 0 is the main actor, distinct from spawned worker actors `S lane`. `W.reachable_main_separation` derives that its worker-task entry is absent. The current queue invariant therefore gives actor 0 `Returned /\ Free`; a real main lock request/acquisition would violate that classification during `Acquiring`/`Held`. The current stop invariant gives every absent actor `Available`, whereas `stopWorkers` invokes `H.Swap true` on actor 0 and temporarily has `WaitingSwap true`. `SourceTypedRefAwait.Call` has only Get and Modify, so its existing Get-fit predicate cannot be relabeled as a Swap fit. Both extensions need new, separately named main/provider classifications. Creating a fake worker task at actor 0 or claiming the old whole invariant unchanged through those phases is rejected.

`G.PCFit (Legacy (W.PopRunning ...))` is only ordinary `CP.Valid`, not an exact residual-of-`DP.pop` certificate. That grammar admits other well-typed free programs, including a notification tail. A hypothetical `Ready (DP.NotifyOne next)` at a legacy pop PC therefore does not establish that upstream `popDeferred` contains a notification. A real provider must carry release/defer origin control and its exact program residual; the old pop residual obligation remains separate.

## Smallest immediately constructive increment: state/table transport

The next bounded implementation proposal is a new **transport-only** module, with no `Step` constructor and no provider reachability claim. It uses aliases `R` for the frozen refined foundation, `G` for its queue/count invariant, `S` for its stop invariant, and `M` for the scheduler mutex.

Proposed concrete definitions, all pointwise and requiring no functional extensionality:

1. `wake_task t`: if `R.taskPC t = R.Idle timing low high R.Sleeping`, return the same origin/timing/range with `R.Reacquiring`; otherwise return `t`.
2. `wake_one_table table sleeper actor`: apply `option_map wake_task` only when `actor = sleeper`; otherwise return `table actor`.
3. `wake_all_table table actor := option_map wake_task (table actor)`.
4. `transport s table mutex`: retain `origins`, `drainRef`, and `mainPC`, use the specified task table, and set the common runtime to `R.mutex_common s mutex`. This changes only the scheduler mutex inside the common runtime.
5. `wake_one_state s sleeper mutex := transport s (wake_one_table (R.tasks s) sleeper) mutex` and `wake_all_state s := transport s (wake_all_table (R.tasks s)) (M.notify_all (R.mutex s))`.

Proposed theorem interfaces:

* `sleeping_iff`: `G.Invariant ... s -> (M.threads (R.mutex s) actor = M.Sleeping <-> exists birth timing low high, R.tasks s actor = Some (R.task birth (R.Idle timing low high R.Sleeping)))`. No extra waiter-table completeness premise is allowed. Forward direction exhausts `TaskFit`; `MP.not_sleeping` eliminates `CP.Valid`, and the remaining non-sleeping phases are disjoint constructors. Reverse direction is the existing `IdleFit` field.
* `wake_one_tasks`: under the invariant and the actual equation `M.wake sleeper (R.mutex s) = Some mutex`, the selected task is derived to be Sleeping and becomes Reacquiring with the same origin and local arguments; all other tasks are unchanged. The mutex owner is unchanged and no ownership is granted.
* `wake_all_tasks`: each and only previously Sleeping task becomes Reacquiring; every nonsleeping task is unchanged. This is a pointwise theorem for **all actors**, not a single selected-worker update. The output contains no Sleeping task or physical Sleeping thread at that instant.
* `wake_one_invariant`: `G.Invariant ... s -> M.wake sleeper (R.mutex s) = Some mutex -> G.Invariant ... (wake_one_state s sleeper mutex)`.
* `wake_all_invariant`: `G.Invariant ... s -> G.Invariant ... (wake_all_state s)`.
* `notification_frames`: both transports preserve all queue locals, routing/records/tree/count reference states, the deferred active/transaction fields, outer stop reference, commit mutex and commit-wait reference, promises/installer workers/pending map, live/self/counters, origins/drain/main. Only scheduler thread phases and the corresponding Sleeping task PCs change. Precise setter equations are the proof obligations, not a generic supplied frame predicate.
* `stop_fit_transport`: `S.Invariant s` is preserved by both transports. Sleeping and Reacquiring are both nonpending in the old stop classifier, and the entire outer reference is unchanged. Existing outer reference history/Good witnesses can be retained verbatim; this says nothing about a new main Set operation.
* `finite_notification_choice`: from `G.Invariant`, construct either a real sleeper plus the actual `M.wake` equation and its derived updated task, or the existing no-sleeper fact. Use `M.Finite.notify`; no classical choice, assumed sleeper, or progress oracle is needed. In the empty case the physical/task transport is identity; a future provider must still consume its actual notification instruction.

The Core proof should work from `Q.Valid`, `Q.Quiet`, tree-only state, and finite mutex support. It must not assume global `AM.Valid` during an exceptional held read. For notification-specific rebasing, all Acquiring phases remain Acquiring; ordinary callers are not Sleeping by `MP.not_sleeping`; the shared raw transition and unchanged tree/count fields supply the remaining rebase premises. A generic notification rebase lemma may be needed rather than imposing the existing idle helper's selected-Returned-actor premise on this pure theorem. The exact shared definitions and existing rebase lemmas are pinned in the JSON.

Held-reader `Coherent`, retained count reply, `Protected`, and `FalseStop` survive because the reader is Held (hence not Sleeping), ownership/active/transaction and both reference threads are unchanged. Sleeping and Reacquiring do not require a current-count claim. Waking neither refreshes a retained reply nor establishes that it equals the current reference value. It grants only the opportunity to compete for reacquisition; the old actual `M.acquire` guard remains necessary.

No theorem here is named or stated as `R.Step`, `W.Step`, a source provider, a native wake, fairness, eventual wait return, or whole worker recurrence. A physical `M.Step`/raw primitive projection can be stated separately and explicitly labeled physical only. `R.step_other` is inapplicable to notifyAll, which changes an unbounded pointwise set of task PCs.

## Separately named future provider state and exact conditional interfaces

After transport, the smallest source-control addition is a **stopWorkers suffix** on an extended main state. It is simpler than completing installer publication/release or commit self-install/defer, but its enclosing call-site reachability is still a separate obligation. This document does not authorize its implementation.

Use one authoritative worker task table and common runtime, plus a new `MainPC`; do not duplicate them in an independently mutable saved `R.State`. An old-state embedding preserves every field and starts in `ExistingSpawn (R.mainPC s)`. A later `MainPC` family must distinguish actual commit/catch/report control from the stop suffix. For that suffix retain `resolveAll` and the actual return continuation, with PCs:

`StopSetBegin -> StopSetPending -> StopLockBegin -> StopLockPending -> StopUnlock -> StopNotifyAll -> StopCleanup/StopReturn`.

For a precise projection interface, the new main-control envelope can carry an immutable `prefixPC` and a current provider/commit PC. Define `old_view` pointwise as the old `R.state` with the same common runtime, worker table, origins and drain, and that `prefixPC`; embedding sets it to the actual old `R.mainPC`. This projection is only a view for evaluating the old fit predicates. Advancing new main control does not become an old main transition or an old `R.Runs` history. The source-entry rule must establish the enclosing prefix/call-site context; merely storing a context value does not authorize a stop invocation.

The only primitive rules proposed for the suffix are:

1. At `StopSetBegin`, actual `H.invoke bool unit 0 (H.Swap true)` creates `StopSetPending`. A separate `MainSwapFit` is `WaitingSwap true` while pending; `P.tick 0` can stutter on a missing cell, or its actual `Swapped 0 old true` event advances to `StopLockBegin`. The successful event derives `cell = Some true` and the real retained old reply; neither is an endpoint premise. No `AW.Get` fit is reused for Swap.
2. At `StopLockBegin`, actual `M.begin 0`; at `StopLockPending`, actual `M.acquire 0`. Their private queue local remains Returned. Actual acquisition plus the physical invariant derives inactive/no-transaction resources. No unowned-state premise or eventual-acquisition claim replaces the primitive guard.
3. At `StopUnlock`, actual `M.unlock 0` using the derived inactive resource. At `StopNotifyAll`, apply the actual scheduler `M.notify_all` and **simultaneously** map every worker Sleeping task to Reacquiring, then enter the literal optional-cleanup/return continuation.
4. Interleavings are individual, source-authorized worker/provider primitive rules in the same extended state. There is no arbitrary `AM.Step`/foreign callback. In particular, the `foreign` constructor of `SourceSchedulerStopControl` is not copied into the new global machine.

`MainQueueFit` must separately specify Returned+Free at set/lock-begin/notify/return, Returned+Acquiring at lock-pending, and Returned+Held+derived inactive/no-transaction at unlock. Nonzero worker actors retain the old task-indexed fit (with later installer-provider cases added separately); actor 0 must remain absent from the worker table. The new stop fit gives main actor 0 its exact Swap phase, worker actors the old task-selected Get fit or Available classification, and all truly unused actors Available. The two old all-actor invariants are **not** claimed unchanged across those main phases.

Worker Get invokes/ticks and main Swap invokes/ticks are individually authorized by their actual PCs. `ThreadFrames.invoke_other/tick_other` preserve the other actors' Get fits and retained replies. The logical reference invariant is `exists value, P.Good value raw` plus actual `H` history/observations, not a constant initial false value. After the successful Set, a stronger logical `Good true` fact must be derived and preserved over the permitted Get actions; `cell = Some true` is only the immediate exchange fact, because a real Get may temporarily hold the cell. A retained old false reply remains an old reply and is not rewritten to true by the writer's action.

Candidate conditional interfaces are:

* `embed_fits`: actual old initialized worker prefix, the existing Future/origin separation, and the old source invariants imply extended fit at `ExistingSpawn`. This does not invent a path from spawn to commit or stop.
* `main_primitive_frames`: an actual main invoke/tick/request/acquire/unlock/notify instruction derives its common-runtime projection, preserves unrelated workers' physical/reference resources, and performs the exact notification task updates when applicable.
* `stop_suffix_one`: the new extended invariant plus one literal stop-suffix rule preserves that extended invariant. The fresh main classifier is necessary; the old whole `G.Invariant` or `S.Invariant` is not substituted for it.
* `old_fit_projection`: erasing a provider state can recover the old all-actor queue fit only when actor 0 is Returned+Free and all other tasks are old-form-compatible; the old stop fit additionally requires main Available. These are explicit phase-local projection conditions, not new prerequisites on worker endpoint theorems.
* `stop_notify_pointwise`: an actual `StopNotifyAll` step yields the exact all-worker Sleeping→Reacquiring map, unchanged mutex owner, and immediate absence of sleepers. It does not imply future absence of sleepers, wait completion, or a stopped whole worker.
* `entered_from_source`: still missing. The normal edge must come from the actual commit result and report-registration continuation at lines 1017–1049; the exception edge must come from the actual catch at 1020–1022, preserving the main resources needed at the entry. An assumed completed stop call, arbitrary `StopEntry` token, or supplied post-state cannot discharge this interface.

An isolated suffix theorem may be conditional on its concrete entry PC and the explicitly stated pre-state fit; it must be labeled a local suffix theorem. It is not an initialized whole-program path until the last interface is proved. Whether every actual exception path returns the required main queue/ref resources must be proved from those source phases rather than silently assumed.

## Later notifyOne integration and existing reusable source controls

`SourceSchedulerReleaseControl` already spells out dependency issue/tick/deliver, collected-buffer entry, owner-selected queue commands, count/tree ticks, and return. `SourceSchedulerReleaseQueueNotify.notify/notifications` derives actual selected `DP.NotifyOne` execution and finite choice. `SourceSchedulerDeferredTailCaller.Notify` distinguishes a real `M.wake` from the explicit no-sleeper no-op. These are useful physical/control results, but their output does not update the authoritative refined task table.

A future installer PC must enter this release control only after the actual successful claim, computation, publication, and **separate commit handshake**. `SourcePromiseInstallerControlledTail.Executed` records the order, but supplying that completed relation as a new transition would hide the steps that need interleaving. `W.InstallBoundary` is not evidence that they already ran. Source `noMark` and promise/publication conditions must stay explicit.

A future commit-main PC must enter `DP.defer key` only after the actual self-install result is `Some key` and the actual self-statistics write. `SourceParallelRuntimeCommitInstallControl.defer` and `SourceSchedulerControlledDefer.Call` are existing ordering/result relations, not a main microstep path from current `R.mainPC`. The generated queue call must be entered through the existing real `CallEntry.enter (Defer key)` operation, then run one selected command/tick at a time; it is not a scheduler-state stutter.

For either provider, a notifyOne microstep must require both the genuine provider PC/residual provenance and the actual local `Ready (DP.NotifyOne next)`. It consumes that local program constructor. If `TailCaller.wake` selects sleeper `w`, use `wake_one_table` for `w` and advance the provider's own PC/local; if `TailCaller.empty` holds, consume the same program with no physical wake. Derive provider≠sleeper from its free-mode grammar and actual sleeping phase, rather than assume it. Preserve source order and the exact remaining notification budget derived from `rest`, including the zero-notification cases. The source operation can change more than the notifying actor's task; all affected waiter updates are mandatory.

No existing whole `AM.Valid` theorem is used without checking its domain. The new held-reader exception prevents blindly lifting old ambient-completion lemmas. Release/defer entry and queue-command preservation will need the enlarged task/local relation, exact source-selected reference-tick authorization, transaction ownership, and concrete foreign-reader frames. These are open proofs, not new blanket endpoint assumptions.

## Scope and recommended next authorization

Authorize only the transport-only increment first: exact Sleeping discrimination, one/all task updates, physical/core/queue-count/stop preservation, finite choice, and concrete frames. It can be proved from the frozen source definitions without a provider PC, additional endpoint premise, scheduler progress, or a change to existing theorems. Then review concrete declarations for the main stop suffix and its separate fit, followed by the actual enclosing source-entry bridge. Release/defer integration requires their additional missing caller control.

Still open: main spawn/commit/catch/report integration, installer and release/defer reachability, preservation for the enlarged global machine, all relevant count/tree/record/promise/stop request authorization, original Future/spawn/origin obligations, exact legacy-pop residuals, spurious-wake semantics if included, finite holder scheduling, wait return, fairness, recursive worker completion, native object identity, and the final whole-port correspondence/audit. None is discharged by notification transport or an immediate no-sleeper observation.
