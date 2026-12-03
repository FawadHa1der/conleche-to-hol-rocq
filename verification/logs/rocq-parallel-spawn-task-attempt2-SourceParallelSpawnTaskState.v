(** Source-only draft, uncompiled. One state contains the worker-PC table,
    its single common runtime, the origin ledger, drain reference and spawn
    PC. A source asTask transition allocates both origin and Working cell.
    Worker transitions inspect the stored PC; no generic runtime/table
    synchronization callback is admitted. Actor assignment and handles are
    still abstract identities. Commit/wait/cleanup transitions are not yet
    part of this relation: their foreign-step provenance remains open. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelTaskRegistration.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelWorkerTaskStore.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelSpawnTaskState.
Module T:=SourceParallelWorkerTaskStore.
Module O:=SourceParallelInstallTaskOrigins.
Module X:=SourceParallelInstallSpawnPrefix.
Definition Drain:=SourceParallelTaskRegistration.Drain.
Record State:=state{pool:T.State;origins:O.Ledger;
 drainRef:SourceTypedRefProtocol.State Drain unit;pc:X.Phase}.
Definition runtime s:=T.runtime(pool s).
Definition initial common:=state(T.empty common)[]
 (SourceTypedRefProtocol.initial(SourceParallelTaskEffects.Return tt))X.Start.
Definition cellOrigin(cell:T.Cell):=match cell with
 |T.Working origin _ _|T.Completed origin _=>origin end.
Definition Known(s:State):=forall handle cell,T.tasks(pool s)handle=Some cell->
 O.handle(cellOrigin cell)=handle /\ In(cellOrigin cell)(origins s).
Lemma initial_known common:Known(initial common).
Proof. intros handle cell At;discriminate. Qed.
Lemma fresh_absent s handle:Known s->O.Fresh handle(origins s)->T.tasks(pool s)handle=None.
Proof.
 intros Good Fresh;destruct(T.tasks(pool s)handle)as[cell|]eqn:At;[|reflexivity].
 destruct(Good handle cell At)as[Handle Member];exfalso;apply Fresh.
 unfold O.handles;apply in_map_iff;exists(cellOrigin cell);split;assumption.
Qed.
Lemma updated_known(s:State)handle cell common ledger drain phase:
 Known s->(forall origin,In origin(origins s)->In origin ledger)->
 O.handle(cellOrigin cell)=handle->In(cellOrigin cell)ledger->
 Known(state(T.updated(pool s)handle cell common)ledger drain phase).
Proof.
 intros Good Retained Handle Member target found At;cbn[pool T.tasks T.updated]in At.
 destruct(Nat.eq_dec target handle)as[Same|Different].
 - subst target;rewrite T.put_same in At;injection At as Equal;subst found;split;assumption.
 - rewrite T.put_other in At by exact Different.
   destruct(Good target found At)as[OldHandle OldMember];split;[exact OldHandle|apply Retained;exact OldMember].
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
Inductive Event:=Clock(time:nat)|Spawned(handle actor lane:nat)|LoopEnded
 |Registered(tasks:list nat)(ticks:X.DrainTicks)|AllocatedCounters
 |Worker(event:T.Event).
Inductive Step:State->Event->State->Prop:=
 |clock:forall workers ledger drain time,
 Step(state workers ledger drain X.Start)(Clock time)
 (state workers ledger drain(X.Spawning time 0[]))
 |spawn:forall workers ledger drain time lane tasks handle actor,
 lane<jobs->O.Fresh handle ledger->
 Step(state workers ledger drain(X.Spawning time lane tasks))(Spawned handle actor lane)
 (state(T.updated workers handle
  (T.Working(O.origin handle O.Dedicated(O.worker sharedId noMark lane))actor
   (T.Loop SourceStats.empty None 0 0))(T.runtime workers))
  (O.allocate ledger handle sharedId noMark lane)drain(X.Spawning time(S lane)(tasks++[handle])))
 |spawn_done:forall workers ledger drain time tasks,
 Step(state workers ledger drain(X.Spawning time jobs tasks))LoopEnded
 (state workers ledger drain(X.RegisterDrain time tasks))
 |register:forall workers ledger drain time tasks ticks written old,
 SourceParallelTaskRegistration.setDrain owner tasks drain ticks written old->
 Step(state workers ledger drain(X.RegisterDrain time tasks))(Registered tasks ticks)
 (state workers ledger written(X.AllocateCounters time tasks))
 |allocate:forall workers ledger drain time tasks,
 Step(state workers ledger drain(X.AllocateCounters time tasks))AllocatedCounters
 (state(T.state(X.countersNew(T.runtime workers))(T.tasks workers))ledger drain(X.CommitReady time tasks))
 |advance:forall s handle origin actor workerPC events next common,
 T.tasks(pool s)handle=Some(T.Working origin actor workerPC)->
 T.Round mode fuel pins ds hash parts base gate jobs actor(O.lane(O.code origin))(O.noMark(O.code origin))
 workerPC(runtime s)events next common->
 Step s(Worker(T.Advanced handle events))
 (state(T.updated(pool s)handle(T.Working origin actor next)common)(origins s)(drainRef s)(pc s))
 |publish:forall s handle origin actor timing low high,
 T.tasks(pool s)handle=Some(T.Working origin actor(T.Returning timing low high))->
 Step s(Worker(T.Published handle timing))
 (state(T.updated(pool s)handle(T.Completed origin(inr timing))(runtime s))(origins s)(drainRef s)(pc s)).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall before event mid events after,Step before event mid->Runs mid events after->
 Runs before(event::events)after.
Theorem known_step before event after:Step before event after->Known before->Known after.
Proof.
 intro Actual;destruct Actual as[workers ledger drain time|
 workers ledger drain time lane tasks handle actor Inside Fresh|
 workers ledger drain time tasks|workers ledger drain time tasks ticks written old Stored|
 workers ledger drain time tasks|s handle origin actor workerPC events next common At Round|
 s handle origin actor timing low high At];intro Good;try exact Good.
 - eapply (updated_known(state workers ledger drain(X.Spawning time lane tasks)));[exact Good| |reflexivity|].
   + intros birth Member;apply O.allocation_retains;exact Member.
   + unfold O.allocate;apply in_or_app;right;left;reflexivity.
 - destruct(Good handle(T.Working origin actor workerPC)At)as[Handle Member].
   eapply (updated_known s);[exact Good|intros birth Present;exact Present|exact Handle|exact Member].
 - destruct(Good handle(T.Working origin actor(T.Returning timing low high))At)as[Handle Member].
   eapply (updated_known s);[exact Good|intros birth Present;exact Present|exact Handle|exact Member].
Qed.
Theorem known_history before events after:Runs before events after->Known before->Known after.
Proof. intro Actual;induction Actual;intro Good;[exact Good|apply IHActual;eapply known_step;eassumption]. Qed.
(** The new cell is created by the same source transition as the ledger
    entry. Its pre-state absence follows from the reachable ledger, rather
    than an additional assumed task-table synchronization fact. *)
Theorem spawned_creation workers ledger drain time lane tasks handle actor:
 Known(state workers ledger drain(X.Spawning time lane tasks))->O.Fresh handle ledger->
 T.Step mode fuel pins ds hash parts base gate jobs sharedId
 (O.allocate ledger handle sharedId noMark lane)workers(T.Created handle actor lane)
 (T.updated workers handle
  (T.Working(O.origin handle O.Dedicated(O.worker sharedId noMark lane))actor
   (T.Loop SourceStats.empty None 0 0))(T.runtime workers)).
Proof.
 intros Good Fresh;eapply T.create.
 - unfold O.allocate;apply in_or_app;right;left;reflexivity.
 - exact(fresh_absent(state workers ledger drain(X.Spawning time lane tasks))handle Good Fresh).
Qed.
Theorem worker_selected before event after:Step before(Worker event)after->
 T.Step mode fuel pins ds hash parts base gate jobs sharedId(origins before)(pool before)event(pool after) /\
 origins after=origins before /\ drainRef after=drainRef before /\ pc after=pc before.
Proof.
 intro Actual;inversion Actual;subst;split.
 - eapply T.advance;eassumption.
 - repeat split;reflexivity.
 - eapply T.publish;eassumption.
 - repeat split;reflexivity.
Qed.
Theorem created_cell workers ledger drain time lane tasks handle actor:
 let after:=state(T.updated workers handle
  (T.Working(O.origin handle O.Dedicated(O.worker sharedId noMark lane))actor
   (T.Loop SourceStats.empty None 0 0))(T.runtime workers))
  (O.allocate ledger handle sharedId noMark lane)drain(X.Spawning time(S lane)(tasks++[handle]))in
 T.tasks(pool after)handle=Some(T.Working(O.origin handle O.Dedicated(O.worker sharedId noMark lane))actor
  (T.Loop SourceStats.empty None 0 0)) /\ runtime after=T.runtime workers /\ drainRef after=drain.
Proof. cbn[pool T.tasks T.updated runtime drainRef];split;[apply T.put_same|split;reflexivity]. Qed.
Theorem reachable_absence common events s handle:
 Runs(initial common)events s->O.Fresh handle(origins s)->T.tasks(pool s)handle=None.
Proof.
 intros Actual Fresh;apply fresh_absent;[eapply known_history;[exact Actual|apply initial_known]|exact Fresh].
Qed.
End Program.
End SourceParallelSpawnTaskState.
