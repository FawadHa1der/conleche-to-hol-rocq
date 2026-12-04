# Refined queue/count relation and preservation: statement design v1

This file proposes **declarations only** for later review. It does not add a
Rocq implementation, change any invariant or rule, or claim that a proposed
theorem has been checked. The local interference candidate
`SourceSchedulerQueueActorHeldReadInterference.v`, SHA-256
`a068a4c21202d8e3c57505fe536434457185900f1e7f28a98d7b4a9ed5976948`,
and its 1728-module map are uncompiled and pending independent source review.
Ordinary elaboration and kernel acceptance remain required even after that
review. No proof processes, lock, or active Main evidence are used here.

The exact machine remains the sixteen-rule foundation
`d757ca16717ccbc3231bbf42156f20ed39eee84f15049c4187141201e8993828`.
The existing stop-reference invariant
`fce43e41f24d35f10cf3efb581514a66fc18736d27ad70be7840f26836c3106e`
is preserved separately; this proposal neither weakens it nor replaces it.
The prior design v2 and held-entry scope exclusion remain in force.

## Proposed definitions

The provisional module name is `SourceParallelRefinedQueueCountInvariant`.
The notation below uses the exact existing modules: `R` refined foundation,
`W` old worker machine, `Q` queue actor state, `X` queue actor execution,
`L` held-read phases, `V` held-read value, `I` the new local interference
candidate, `CP` caller protocol, `AP` active protocol, `AM` ambient execution,
`Raw` raw deferred state, `N` concurrent refs, `K` deferred lock, `M` mutex,
`T` typed-ref protocol, `DP` deferred caller program, `TO` tree modify-only,
and `FM` finite mutex support. `Packet := R.Packet`. These are source
abbreviations; there are no new abstract observations or opaque predicates.

```coq
Definition Returned (s:R.State) actor := exists answer,
  Q.actors Packet (R.queue s) actor = Q.Ready (DP.Return answer).

Definition Free (s:R.State) actor :=
  M.threads (R.mutex s) actor = M.Idle \/
  M.threads (R.mutex s) actor = M.Released.

Definition Inactive (s:R.State) :=
  K.active (N.control (X.raw Packet (R.queue s))) = None /\
  Raw.transaction Packet (Q.shared Packet (R.queue s)) = None.

Definition Protected (s:R.State) actor :=
  M.threads (R.mutex s) actor = M.Held /\ Inactive s.

Definition FalseStop (s:R.State) actor :=
  T.threads (R.ref s) actor = T.Returned (inl false).

Definition HeldRead (s:R.State) actor phase :=
  Q.actors Packet (R.queue s) actor = L.wanted phase /\
  Protected s actor /\
  V.Coherent Packet actor (L.mkState Packet (R.queue s) phase) /\
  I.Retained Packet actor (L.mkState Packet (R.queue s) phase) /\
  FalseStop s actor.

Definition IdleFit (s:R.State) actor pc := match pc with
| R.LockBegin => Returned s actor /\ Free s actor
| R.LockPending => Returned s actor /\
    M.threads (R.mutex s) actor = M.Acquiring
| R.LockedStopBegin | R.LockedStopPending | R.UnlockBegin =>
    Returned s actor /\ Protected s actor
| R.HeldCount phase => HeldRead s actor phase
| R.Sleeping => Returned s actor /\
    M.threads (R.mutex s) actor = M.Sleeping
| R.Reacquiring => Returned s actor /\
    M.threads (R.mutex s) actor = M.Reacquiring
end.

Definition PCFit (s:R.State) actor pc := match pc with
| R.Legacy (W.PopRunning _ _ _) => CP.Valid Packet actor (R.queue s)
| R.Legacy _ => Returned s actor /\ Free s actor
| R.Idle _ _ _ idle => IdleFit s actor idle
end.

Definition TaskFit (s:R.State) actor := match R.tasks s actor with
| None => Returned s actor /\ Free s actor
| Some task => PCFit s actor (R.taskPC task)
end.

Definition Core hash base gate ds jobs (s:R.State) :=
  Q.Valid Packet hash base gate ds jobs (R.queue s) /\
  Q.Quiet Packet (R.queue s) /\
  TO.Only (X.raw Packet (R.queue s)) /\ FM.Good (R.mutex s).

Definition Invariant hash base gate ds jobs (s:R.State) :=
  Core hash base gate ds jobs s /\ forall actor, TaskFit s actor.
```

`R.tasks` is authoritative. This relation is not evaluated solely at
`R.legacy_view`, which deliberately maps every new Idle phase to the same old
WaitBoundary. The missing-task case is included explicitly, rather than
allowing unregistered queue activity.

Only protected held phases require active=None/no transaction. Sleeping,
Reacquiring and LockPending must allow another actor's active transaction.
Every HeldCount phase has exact `L.wanted`; Ready/Dispatch impose no count
value equality, Pending uses V's conditional retained-reply coherence, and
Resume/Done have both value coherence and actual count Retained. The stop
field is the actual retained false reply, not the current stop value or a
physical Some-cell assertion. It applies throughout HeldCount only; a true
stop reply can also lead to UnlockBegin.

The legacy PopRunning clause retains its old ordinary CP.Valid, including
the returned-local case. It intentionally does **not** identify an exact
literal Pop residual. That stronger correspondence remains necessary before
adding old pop command rules to this refined machine. The current slice
uses only legacy count ticks, whose pending local/request fit is derived
from actual tick success and quietness.

## Proposed theorem interfaces

All declarations below are proposals. No output invariant, completed worker
call, or endpoint equivalence is supplied as an additional premise.

```coq
Theorem held_owner hash base gate ds jobs s actor :
  Invariant hash base gate ds jobs s -> Protected s actor ->
  M.owner (R.mutex s) = Some actor.

Theorem held_unique hash base gate ds jobs s first second :
  Invariant hash base gate ds jobs s ->
  Protected s first -> Protected s second -> first = second.

Theorem selected_read hash base gate ds jobs s actor birth timing low high phase :
  Invariant hash base gate ds jobs s ->
  R.tasks s actor = Some (R.task birth (R.Idle timing low high (R.HeldCount phase))) ->
  L.Invariant Packet actor hash base gate ds jobs
    (L.mkState Packet (R.queue s) phase) /\
  V.Coherent Packet actor (L.mkState Packet (R.queue s) phase) /\
  I.Retained Packet actor (L.mkState Packet (R.queue s) phase) /\
  FalseStop s actor.

Theorem locked_ambient hash base gate ds jobs s actor birth timing low high pc :
  Invariant hash base gate ds jobs s ->
  R.tasks s actor = Some (R.task birth (R.Idle timing low high pc)) ->
  (pc = R.LockedStopBegin \/ pc = R.LockedStopPending \/ pc = R.UnlockBegin) ->
  AM.Valid Packet hash base gate ds jobs (R.queue s).

Theorem preserved_step hash base gate ds jobs before actor after :
  R.Step before actor after -> Invariant hash base gate ds jobs before ->
  Invariant hash base gate ds jobs after.

Theorem preserved hash base gate ds jobs before actors after :
  R.Runs before actors after -> Invariant hash base gate ds jobs before ->
  Invariant hash base gate ds jobs after.
```

`held_owner` is a local consequence of shared mutex validity; Protected is a
pre-state resource, not a final-state premise. `selected_read` derives
L.OtherProtocol from the complete task relation: ordinary legacy Pop actors
have CP.Valid; other ordinary locals are Returned; a second exceptional held
reader is impossible by mutex uniqueness. `locked_ambient` similarly
reconstructs all-active protocol **at the indicated locked non-read phase**.
Neither declaration asserts AM.Valid during an active held read.

Initialization keeps the exact old worker parameters and actual old history.
The explicit `mode`, `fuel`, `pins`, and `parts` below provide the existing
semantic projection's parameters, not assumptions about a final state.

```coq
Theorem embedded_initialized
  (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
  (ds:list Declaration) (hash:Name->nat) (parts:nat)
  (base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
  (gate jobs sharedId:nat) (noMark:bool) stride programs actors old :
  W.Runs ds hash base gate jobs sharedId noMark
    (W.initial ds hash base gate jobs stride programs) actors old ->
  Invariant hash base gate ds jobs (R.embed old).

Theorem initialized_history
  (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
  (ds:list Declaration) (hash:Name->nat) (parts:nat)
  (base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
  (gate jobs sharedId:nat) (noMark:bool) stride programs prior old later after :
  W.Runs ds hash base gate jobs sharedId noMark
    (W.initial ds hash base gate jobs stride programs) prior old ->
  R.Runs (R.embed old) later after ->
  Invariant hash base gate ds jobs after.
```

The old history is an actual initialized prefix; `R.Runs` is the separately
named refined execution relation. This cannot be relabeled as an old W.Runs
continuation from WaitBoundary. In the proof plan, old B.tracked_reachable
and B.protocol_reachable supply returned/free or ordinary Pop protocol for
every task and absent actor; W.initialized_scheduler supplies Core. All new
Idle clauses are initially vacuous. B.tracked_step's spawn case still relies
on its original Future premise, and B.tracked_reachable constructs that
allocation property through the old history. That reasoning must be reused
intact; neither fresh task allocation nor cursor/record/counter queue-local
frames may be dropped. No new spawn rule is introduced here.

A future branch consequence may then be proved from the invariant:

```coq
Theorem done_read_facts hash base gate ds jobs s actor birth timing low high value :
  Invariant hash base gate ds jobs s ->
  R.tasks s actor = Some
    (R.task birth (R.Idle timing low high (R.HeldCount (L.DoneRead value)))) ->
  value = V.value Packet (R.queue s) /\
  T.threads (L.ref Packet (R.queue s)) actor = T.Returned (inl value) /\
  FalseStop s actor /\ Protected s actor /\
  value = SourceTreeCore.size
    (SourceDeferredCriticalStages.tree
      (K.queue (N.control (X.raw Packet (R.queue s))))).
```

This proposed theorem assumes only the proved pre-state invariant and the
actual selected task PC, not a supplied count/current-value equality,
owner, zero-count resource, or completed count endpoint. Its use on an
initialized run depends on the unproved initialization and preservation
theorems above. It does not assert that such a PC is eventually reached.

## Exact sixteen-case preservation plan and unresolved obligations

| Rule | Own actor and shared preservation | Other actors and retained facts |
| --- | --- | --- |
| wait_entry | Existing legacy WaitBoundary Returned/Free becomes LockBegin; queue/ref unchanged. | Task table changes only selected actor; all physical observations unchanged. |
| request | Real begin plus Returned local establishes Acquiring; IM.preserved gives Valid/Quiet; actual M.Step preserves finite support; tree ref unchanged. | Exact request thread frames preserve even Sleeping. For any held reader use I.held_foreign_request with its mandatory Returned-local guard; outer stop ref is framed separately. |
| acquire | Successful acquire derives owner/Held/noTxn/active None using I.acquired_resources; finite support and tree-only persist. | Any existing protected owner would contradict acquire's old owner None. Other phase/local/protocol frames come from the actual setter and primitive, not blanket ambient validity. |
| locked_invoke | Queue unchanged; LockedStopBegin protected resources transfer to LockedStopPending. | Held readers are different task actors; actual invoke_other preserves their false-stop reply. |
| stop_tick | Queue unchanged; task table unchanged. | R.StopPending disjointness with every HeldCount derives actor inequality; actual tick_other retains each reader's false-stop reply. |
| locked_true | Returned/protected queue resources pass to UnlockBegin, with no false-stop requirement there. | Common runtime unchanged. |
| held_entry | Locked task plus uniqueness recovers all-active protocol; actual HE.Ready provides false-stop and physical entry. L.entered initializes exact ReadyRead; Coherent/Retained are initially True. Tree/raw refs and mutex are unchanged. | Every other active actor is ordinary; a second held reader would violate ownership uniqueness. Other queue locals and stop replies are framed by actual entry. |
| read_local | Inspect the genuine L.Step with non-Pending source: dispatch, Get invoke, or finish. I.held_read_one preserves invariant/coherence/count reply; actual L.stable frames mutex/tree/transaction. | L.other_local and CP.one retain ordinary Pop protocol. Protected ownership excludes a second exceptional actor. The queue setter retains outer stop. |
| read_resume | Construct the actual L.resume from its exact pending local and physical retained reply; I.held_read_one establishes ResumeRead Retained. | Concrete setter/local/reference frames, as above. |
| count_tick | I.tick_request_fit derives a real pending caller; I.held_refresh handles any selected held-reader phase. Mutex/transaction and all locals are framed; Core follows actual refresh. | Other protected non-read phases retain noTxn through the raw setter and active=None through the exact existing SourceDeferredRawFrames.count_observed lemma. No protected owner means a valid legacy writer transaction may advance. Any held reader's false stop is framed by the outer queue setter, not by I. |
| zero_wait | Coherent and Retained at DoneRead0 supply actual count/current zero; inactive agreement gives zero tree size. The actual M.wait establishes Sleeping and preserves Core. | No second protected owner; other mutex threads—including Sleeping—are framed by the actual wait. Selected reader exits exception; its queue local is Returned. |
| nonzero_unlock | DoneRead value≠0 transfers Returned/protected resources to UnlockBegin; value is current by Coherent. | Physical state unchanged; remove only the selected held-reader exception. |
| unlock | Actual M.unlock produces Released and real refined Legacy StopBegin; preserved tree/finite/shared fields. | Protected-owner uniqueness excludes another held reader; actual other-thread/local/reference frames retain other TaskFit. No old worker transition is invented. |
| reacquire | Actual acquisition from the existing Reacquiring thread derives Protected and moves to UnlockBegin. | Same ownership exclusion and physical frame argument as acquire. This rule does not supply a reachable notification path. |
| recurrent_invoke | Legacy StopBegin→StopWaiting retains Returned/Free; queue unchanged. | HeldCount actors are distinct; actual invoke_other preserves their false stop. |
| recurrent_reply | Legacy StopWaiting→Returning/PopBoundary retains Returned/Free; physical state unchanged. | All other task/reference facts unchanged. |

Additional required proof facts are explicit:

* The new local candidate must first pass independent proof-source review;
  all its actual elaboration/kernel obligations remain pending.
* Prove Core's tree-only and finite support directly through the appropriate
  real queue/raw/mutex projections. The existing AM.one must not be invoked
  on a fabricated AM.Valid while an exceptional held reader is active.
* Distinguish the existing general active-field frame from stronger value
  framing: `SourceDeferredRawFrames.count_observed` proves
  `K.active (N.control next) = K.active (N.control before)` for any actual
  observe_count result, so it suffices for protected non-read phases when
  combined with the raw setter's noTxn frame. Equality of the whole staged
  control/value instead needs the protected Safe None/Good/read-event
  argument (`I.protected_count` and `V.observed_control`, or I's held-reader
  refresh theorem). Mutex equality alone proves neither fact.
* Prove per-task local and phase preservation for **all** observers, including
  absent tasks. Notifications are absent, so request/acquire/wait/unlock can
  use their exact selected-thread frames even for sleeping observers. A later
  notifyAll cannot reuse this plan without representing every awakened PC.
* Prove each selected held read obtains L.OtherProtocol from authoritative
  TaskFit and ownership uniqueness. Do not assume L.Invariant as an extra
  field merely to bypass that connection.
* Prove the outer false-stop field through actual common-runtime setter
  identities and source-PC actor discrimination. The queue-only I module
  proves no stop-reference retention theorem.
* Keep local source authorization separate from physical preservation. The
  actual R.count_tick witness and derived pending/request fit are both needed;
  arbitrary Q count ticks are not added as worker transitions.

There is no proposed notifier provider, generic foreign callback, remaining
legacy/main rule, termination/fairness theorem, or initialized completed
worker endpoint. At most the future implementation would establish this
concrete safety slice and branch data on actual refined histories. It would
not close native identity, whole-worker recurrence, the old held-entry
projection gap, or the end-to-end checker correspondence.

`ready=false`, `proof_acceptance=false`, and `full_port_complete=false`.
This statement design itself authorizes no proof implementation or execution.
