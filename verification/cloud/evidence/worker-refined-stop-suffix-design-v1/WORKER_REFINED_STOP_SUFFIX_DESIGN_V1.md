# Separate stopWorkers suffix — statement design V1

Source design only; no new Rocq implementation or execution authorization. The frozen 16-rule worker foundation, stop/queue invariants, and notification transport stay unchanged. The 1732-module candidate is still uncompiled. `full_port_complete=false`.

## State and exact fits

Use a separately named state with one common runtime, one authoritative worker-task table, origins, drain reference, an immutable `prefixMain : SpawnPrefix.Phase`, and a new `StopPC`. There is no second mutable worker/runtime copy. `view s` is the corresponding old `R.state` using `prefixMain`; it is only a fit/projection view. Parameters `resolveAll` and a normal/exceptional call-site descriptor are retained data, not an authorization token or callback.

Proposed control:

`SetBegin | SetPending | LockBegin | LockPending | Unlock | NotifyAll | Next`.

`Next` is the boundary before the actual optional promise cleanup/return. It does not perform cleanup, a join, or a worker endpoint. Every new rule preserves the call-site data and `prefixMain`. The machine must keep `tasks 0 = None`; main actor 0 is never made into a worker task.

Let `q = R.queue (view s)`, `mu = R.mutex (view s)`, and `ref = R.ref (view s)`. Reuse exact old local predicates on `view s`:

* `WorkersQueue s := forall actor, actor <> 0 -> G.TaskFit (view s) actor`.
* `WorkersStop s := forall actor, actor <> 0 -> S.Required (S.busy (tasks s) actor) ref actor`.
* `MainReturned s := G.Returned (view s) 0`.
* `MainQueue s := MainReturned s /\ match pc s with LockPending => M.threads mu 0 = Acquiring | Unlock => G.Protected (view s) 0 | _ => G.Free (view s) 0 end`.
* `MainStop s := match pc s with SetPending => P.threads ref 0 = P.WaitingSwap true | _ => GetCall.Available bool unit 0 ref end`.
* `StopValue s := (exists value, P.Good value ref) /\ (pc s <> SetBegin -> pc s <> SetPending -> P.Good true ref)`.
* `Valid ... s := tasks s 0 = None /\ G.Core ... (view s) /\ WorkersQueue s /\ MainQueue s /\ WorkersStop s /\ MainStop s /\ StopValue s`.

These are new predicates, not modifications to old `G.Invariant` or `S.Invariant`. Main queue locals are always Returned; the main mutex phase is not always Free. All nonzero unused actors still satisfy the old absent-task fit. Main stop pending is **WaitingSwap true**, never old `AW.Fits Get`. `Await.Call` has no Swap case. `StopValue` records a logical current value: a Get may hold the physical cell, so persistent `cell = Some true` is not an invariant.

Origins/Future/spawn obligations remain a separate source-origin slice. A derived initial fit may reuse an actual initialized old history and its original Future/separation proofs; it may not introduce a new all-actor endpoint premise. This suffix's main descriptor cannot replace a proof of the real normal or exception call site.

## Exact primitive rules to review before implementation

Only the following rule shapes are proposed. All setters are the existing concrete common-runtime setters, lifted into the new record; no arbitrary final state or frame callback is a constructor premise.

| Rule | Source PC and actual guard | New control/effect |
| --- | --- | --- |
| invoke-set | `SetBegin`; `H.invoke bool unit 0 (H.Swap true) ref = Some raw` | Set outer reference to `raw`; `SetPending`. Fresh invocation removes any stale main reply. |
| blocked-set | `SetPending`; actual `P.tick 0 ref = Some (raw, P.Silent)` | Set outer reference to `raw`; retain `SetPending`. With `MainStop`, this case derives `cell ref = None` and `raw = ref`. |
| exchanged-set | `SetPending`; actual `P.tick 0 ref = Some (raw, P.Swapped 0 old true)` | Set outer reference to `raw`; `LockBegin`. Derive the immediate true cell, actual old reply, main availability and `Good true`; do not assume them. |
| request | `LockBegin`; actual `M.begin 0 mu = Some requested` | Set scheduler mutex; `LockPending`. |
| acquire | `LockPending`; actual `M.acquire 0 mu = Some acquired` | Set scheduler mutex; `Unlock`. Inactivity/no transaction are derived from physical validity and this acquisition. |
| unlock | `Unlock`; actual `M.unlock 0 mu = Some released` | Set scheduler mutex; `NotifyAll`. The old idle-release Allowed guard follows from MainQueue's acquired `Protected` state. |
| notify-all | `NotifyAll` | Apply scheduler `M.notify_all`, simultaneously map **all** Sleeping tasks to Reacquiring using the frozen transport, then `Next`. |
| worker | `actor <> 0` and one exact frozen `R.Step (view s) actor after` | Copy that rule's actual common/task changes; retain the new main PC and immutable data. This is exactly the old 16-rule relation, not arbitrary `AM.Step`, `C.Step`, callback or completed call. |

The worker lift must verify the old rule's source-task guard, unchanged `prefixMain`/origins/drain, and preservation of `tasks 0 = None`; every frozen rule has an actual selected task, and `R.step_other` applies to observer 0. For notifyAll, `R.step_other` is not used: multiple worker PCs change. No rule resumes main from `Next` yet.

This suffix has no generic foreign reference tick. A worker Get tick requires its actual worker pending PC and existing Fits guard; a main Swap tick requires SetPending and the actual actor-0 tick. Existing count/reference ticks remain exactly the frozen worker rule's actor and guards. Successful acquisition remains an actual enabled primitive; no unowned-state or fairness premise supplies it.

## Preservation interfaces and proof obligations

1. **Generalized physical/local facts.** From `Valid`, derive mutex validity from Core, ownership/uniqueness from that physical validity, and a selected nonzero held reader's exact `L.Invariant`, `Coherent`, retained count and false-stop fields. For `L.OtherProtocol`, split observer=0: MainReturned excludes active queue control. For other actors use old `G.local_cases` and mutex uniqueness. No whole `G.Invariant` is assumed. The same argument derives the active-protocol fact when needed at a returned held owner. A main-held owner also excludes other Held readers by physical uniqueness, not by a new endpoint hypothesis.

2. **Worker main-queue frame.** An exact nonzero `R.Step` leaves main's queue local and mutex thread unchanged. If main is at Unlock, preserve active/transaction=None as well. All 16 cases must be checked: count refresh uses the existing phase-independent control/transaction frame; queue commands come only from the selected held reader, with the actual ownership exclusion; request/acquire/wait/unlock affect only the selected nonzero actor. This establishes MainQueue preservation even when actor 0 is Acquiring/Held. It cannot follow by applying old `G.preserved_step` to the current state.

3. **Generalized worker queue preservation.** `Valid s -> actor <> 0 -> R.Step (view s) actor after` derives Core and every nonzero TaskFit after the concrete lift. Reuse the old local `G.task_frame`, `G.mutex_frame`, acquired-resource and phase-independent held-refresh lemmas where their stated premises suffice. Reprove the whole all-actor case analysis with the generalized selected-reader/OtherProtocol fact; do not pass an invented old invariant to `G.selected_read`, `G.count_preserved`, or `G.preserved_step`.

4. **Worker/main stop frames.** Every actual worker stop invoke/tick preserves main thread 0 by `ThreadFrames.invoke_other/tick_other`, including WaitingSwap true. Every actual main invoke/tick preserves all nonzero worker Get fits and retained false replies. Worker task changes use the old pending-kind analysis; main actions do not change worker tasks. `AW.invoked/ticked` is used only for real worker Gets. No existing Get-fit lemma is applied to Swap.

5. **Actual stop observations.** Derive each stop change as an `H.Step`, hence actual `H.Runs`/observations over histories. For a worker tick, its Get fit and actual tick exclude Modify/Swapped; use `P.refinement` to show the logical value is unchanged. Main invocation preserves Good; blocked Swap preserves it; actual Swapped-to-true derives Good true and the real old reply. Therefore the phase-sensitive `StopValue` persists through every allowed interleaving. No supplied completed `SwapFinishControl.Call` or final true state is used. Its existing proof is a source reference for the exact primitive algebra only.

6. **Main mutex frames and resources.** At request/acquire/unlock, main remains Returned. For every nonzero task, use concrete actor frames; mutex phase changes are only at 0, and outer stop/count/thread fields are unchanged. `I.acquired_resources` derives `G.Protected (view after) 0` from Q.Valid plus actual acquisition. Derive idle projection's release guard from that field. Do not assert global inactivity while main is merely Free or Acquiring; another actor may have an active transaction then.

7. **Safe old-fit projections.** From Valid, derive `G.Invariant (view s)` only when main is in a Free phase (`SetBegin`, `SetPending`, `LockBegin`, `NotifyAll`, or `Next`). Derive `S.Invariant (view s)` only when main is not `SetPending`. At `NotifyAll` both projections apply, so the frozen notification invariant/stop transport lemmas can be reused after these derivations. Then recover the new MainQueue/MainStop/StopValue and all-worker pointwise updates. No unqualified old invariant survives every main phase.

8. **One-step and history theorem.** After the above lemmas, prove `Valid s -> NewStep s actor after -> Valid after`, plus actual reference-history and explicitly extended-runtime/physical projections with the proper pre-state guard. Worker held entry still projects through `HE.Step`, not old `C.Step`. Main notification is source-selected only by this local suffix PC; global call-site reachability is not a conclusion.

9. **Local embedding and real entry kept distinct.** A pure `at_set_begin` record construction from an old state with old G/S fits, actual Good and main separation derives new Valid; those pre-state facts follow for the appropriate actual old initialized histories. This is a fit embedding, **not** an execution edge or evidence that a spawn prefix is already at stopWorkers. The still-missing `entered_from_source` must derive the real entry from normal commit outcome plus report registration at upstream lines 1017–1049, or actual catch at 1020–1022, and prove the main resource readiness on that path. No post-state equivalence, arbitrary entry token, completed stop call, or fake worker 0 may replace it.

## Remaining limits and construction order

Implement generalized Core/nonzero-worker/main frame facts first, then actual Swap/Get observation lemmas, then this finite suffix and its preservation. Keep cleanup and enclosing entry out until separately designed. The source normal/exception placement may impose additional real resource proof obligations; report those instead of strengthening initialized endpoint premises.

No claim of eventual lock acquisition, arbitrary-schedule progress, wait completion, absence of future sleepers, no lost wake, complete installer/release/defer execution, full worker recurrence, native CV identity or final port correctness follows from this suffix. Old source origins/Future obligations and exact legacy PopRunning residuals remain open at their original scope. All existing source hashes, 1732-worker/628-promotion maps, active and queued execution controls remain unchanged.
