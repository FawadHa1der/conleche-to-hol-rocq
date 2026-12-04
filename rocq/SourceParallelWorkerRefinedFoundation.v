(** Source-only foundation, not a complete worker or a preservation proof.
    One authoritative refined task table; legacy_view is computed. New
    locked-stop/held-read/decision rules retain the original common runtime.
    Entry into the held residual uses the explicit extended runtime relation,
    not an invented old C.Step. Unlock rejoins an actual refined StopBegin.
    No generic foreign-step, completed-call or notifier callback is admitted.
    Notification providers, main/spawn integration, remaining legacy rules,
    mixed all-actor invariants and constructive holder scheduling are OPEN. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceParallelInstallBody
 SourceParallelInstallTaskOrigins SourceParallelInstallSpawnPrefix SourceParallelTaskRegistration
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelWorkerStopAvailability
 SourceParallelWorkerQueueMutexAvailability SourceParallelWorkerWaitEntryPhases
 SourceParallelWorkerHeldCountContinuation SourceParallelWorkerCountDecision
 SourceParallelHeldEntryRuntime SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs
 SourceSchedulerDeferredLock SourceSchedulerMutex SourceSchedulerIdleMutexActions
 SourceDeferredCallerProgram SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAwait
 SourceTypedRefThreadFrames SourcePromiseCallerAmbient SourcePromiseSelectedQueuePrimitives
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueActorCounterTicks SourceSchedulerCountReadCaller.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerRefinedFoundation.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module F:=SourceParallelWorkerHeldCountContinuation.
Module D:=SourceParallelWorkerCountDecision.
Module HE:=SourceParallelHeldEntryRuntime.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module A:=SourceSchedulerQueueActorAmbientExecution.
Module M:=SourceSchedulerMutex.
Module O:=SourceSchedulerIdleMutexActions.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module AW:=SourceTypedRefAwait.
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive IdlePC:=LockBegin|LockPending|LockedStopBegin|LockedStopPending
 |HeldCount(phase:L.Phase)|UnlockBegin|Sleeping|Reacquiring.
Inductive PC:=Legacy(pc:W.WorkerPC)|Idle(timing:SourceStats.WStats)(low high:nat)(pc:IdlePC).
Record Task:=task{origin:SourceParallelInstallTaskOrigins.Origin;taskPC:PC}.
Record State:=state{
 common:C.State W.Value;
 tasks:nat->option Task;
 origins:SourceParallelInstallTaskOrigins.Ledger;
 drainRef:P.State SourceParallelTaskRegistration.Drain unit;
 mainPC:SourceParallelInstallSpawnPrefix.Phase}.
Definition legacy_pc pc:=match pc with Legacy old=>old|Idle timing low high _=>W.WaitBoundary timing low high end.
Definition legacy_task t:=W.task(origin t)(legacy_pc(taskPC t)).
Definition legacy_view s:=W.state(common s)(fun actor=>option_map legacy_task(tasks s actor))
 (origins s)(drainRef s)(mainPC s).
Definition embedded_task t:=task(W.origin t)(Legacy(W.workerPC t)).
Definition embed s:=state(W.common s)(fun actor=>option_map embedded_task(W.workers s actor))
 (W.origins s)(W.drainRef s)(W.mainPC s).
Definition put table actor value:=fun observer=>if observer=?actor then Some value else table observer.
Definition updated s actor value runtime:=state runtime(put(tasks s)actor value)(origins s)(drainRef s)(mainPC s).
Definition common_changed s runtime:=state runtime(tasks s)(origins s)(drainRef s)(mainPC s).
Definition queue_common s queue:=W.queued(legacy_view s)queue.
Definition mutex_common s mutex:=W.common(E.with_mutex(legacy_view s)mutex).
Definition ref s:=S.reference(legacy_view s).
Definition queue s:=W.scheduler(legacy_view s).
Definition mutex s:=B.mutex(legacy_view s).
Definition StopPending pc:=match pc with
 |Legacy(W.StopWaiting _ _ _)|Idle _ _ _ LockedStopPending=>True|_=>False end.
Definition CountPending pc:=match pc with
 |Legacy(W.PopRunning _ _ _)|Idle _ _ _(HeldCount L.PendingRead)=>True|_=>False end.
Lemma view_common s:W.common(legacy_view s)=common s.
Proof. reflexivity. Qed.
Lemma view_task s actor t:tasks s actor=Some t->W.workers(legacy_view s)actor=Some(legacy_task t).
Proof. intro At;change(option_map legacy_task(tasks s actor)=Some(legacy_task t));rewrite At;reflexivity. Qed.
Lemma embedded_common s:common(embed s)=W.common s.
Proof. reflexivity. Qed.
Lemma embedded_task_at s actor t:W.workers s actor=Some t->tasks(embed s)actor=Some(embedded_task t).
Proof. intro At;change(option_map embedded_task(W.workers s actor)=Some(embedded_task t));rewrite At;reflexivity. Qed.
(** Pointwise view agreement needs no functional extensionality axiom. *)
Lemma embedded_view_at s actor:W.workers(legacy_view(embed s))actor=W.workers s actor.
Proof. change(option_map legacy_task(option_map embedded_task(W.workers s actor))=W.workers s actor);destruct(W.workers s actor)as[[birth pc]|];reflexivity. Qed.
Lemma updated_same s actor t runtime:tasks(updated s actor t runtime)actor=Some t.
Proof. unfold updated,put;cbn[tasks];rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma updated_other s actor t runtime observer:observer<>actor->
 tasks(updated s actor t runtime)observer=tasks s observer.
Proof. intro Different;unfold updated,put;cbn[tasks];apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma updated_resources s actor t runtime:
 origins(updated s actor t runtime)=origins s /\ drainRef(updated s actor t runtime)=drainRef s /\
 mainPC(updated s actor t runtime)=mainPC s.
Proof. repeat split;reflexivity. Qed.

(** All primitives below are source selected by the authoritative task PC.
    Tick labels are the ACTUAL reference actor, not a reader whose local
    progress theorem happened to choose that actor. Global reachability of
    these guards and all-actor preservation remain separate obligations. *)
Inductive Step:State->nat->State->Prop:=
 |wait_entry:forall s actor birth timing low high,
   tasks s actor=Some(task birth(Legacy(W.WaitBoundary timing low high)))->
   Step s actor(updated s actor(task birth(Idle timing low high LockBegin))(common s))
 |request:forall s actor birth timing low high previous requested,
   tasks s actor=Some(task birth(Idle timing low high LockBegin))->
   Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return previous)->
   M.begin actor(mutex s)=Some requested->
   Step s actor(updated s actor(task birth(Idle timing low high LockPending))(mutex_common s requested))
 |acquire:forall s actor birth timing low high previous acquired,
   tasks s actor=Some(task birth(Idle timing low high LockPending))->
   Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return previous)->
   M.acquire actor(mutex s)=Some acquired->
   Step s actor(updated s actor(task birth(Idle timing low high LockedStopBegin))(mutex_common s acquired))
 |locked_invoke:forall s actor birth timing low high raw,
   tasks s actor=Some(task birth(Idle timing low high LockedStopBegin))->
   H.invoke bool unit actor H.Get(ref s)=Some raw->
   Step s actor(updated s actor(task birth(Idle timing low high LockedStopPending))(W.stopped(common s)raw))
 |stop_tick:forall s actor t raw event,
   tasks s actor=Some t->StopPending(taskPC t)->
   AW.Fits bool unit(AW.Get bool unit)(P.threads(ref s)actor)->
   P.tick actor(ref s)=Some(raw,event)->
   Step s actor(common_changed s(W.stopped(common s)raw))
 |locked_true:forall s actor birth timing low high,
   tasks s actor=Some(task birth(Idle timing low high LockedStopPending))->
   P.threads(ref s)actor=P.Returned(inl true)->
   Step s actor(updated s actor(task birth(Idle timing low high UnlockBegin))(common s))
 |held_entry:forall s actor birth timing low high,
   tasks s actor=Some(task birth(Idle timing low high LockedStopPending))->
   HE.Ready actor(legacy_view s)->
   Step s actor(updated s actor(task birth(Idle timing low high(HeldCount L.ReadyRead)))
    (W.common(HE.entered actor(legacy_view s))))
 |read_local:forall s actor birth timing low high pc after,
   tasks s actor=Some(task birth(Idle timing low high(HeldCount pc)))->pc<>L.PendingRead->
   L.Step Packet actor(L.mkState Packet(queue s)pc)after->
   Step s actor(updated s actor(task birth(Idle timing low high(HeldCount(L.phase Packet after))))
    (queue_common s(L.runtime Packet after)))
 |read_resume:forall s actor birth timing low high value,
   tasks s actor=Some(task birth(Idle timing low high(HeldCount L.PendingRead)))->
   Q.actors Packet(queue s)actor=Q.Reading(SourceSchedulerCountReadCaller.Pending L.next)->
   P.threads(L.ref Packet(queue s))actor=P.Returned(inl value)->
   Step s actor(updated s actor(task birth(Idle timing low high(HeldCount(L.ResumeRead value))))
    (queue_common s(L.resumed Packet actor(queue s)value)))
 |count_tick:forall s actor t raw event next,
   tasks s actor=Some t->CountPending(taskPC t)->
   P.tick actor(L.ref Packet(queue s))=Some(raw,event)->
   N.observe_count(X.raw Packet(queue s))raw event=Some next->
   Step s actor(common_changed s(queue_common s(X.refresh Packet(queue s)next)))
 |zero_wait:forall s actor birth timing low high sleeping,
   tasks s actor=Some(task birth(Idle timing low high(HeldCount(L.DoneRead 0))))->
   Q.actors Packet(queue s)actor=Q.Ready(L.next 0)->
   P.threads(ref s)actor=P.Returned(inl false)->
   P.threads(L.ref Packet(queue s))actor=P.Returned(inl 0)->
   K.active(N.control(X.raw Packet(queue s)))=None->M.wait actor(mutex s)=Some sleeping->
   Step s actor(updated s actor(task birth(Idle timing low high Sleeping))(mutex_common s sleeping))
 |nonzero_unlock:forall s actor birth timing low high value,
   tasks s actor=Some(task birth(Idle timing low high(HeldCount(L.DoneRead value))))->value<>0->
   Q.actors Packet(queue s)actor=Q.Ready(L.next value)->
   P.threads(ref s)actor=P.Returned(inl false)->
   P.threads(L.ref Packet(queue s))actor=P.Returned(inl value)->
   Step s actor(updated s actor(task birth(Idle timing low high UnlockBegin))(common s))
 |unlock:forall s actor birth timing low high previous released,
   tasks s actor=Some(task birth(Idle timing low high UnlockBegin))->
   Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return previous)->
   K.active(N.control(X.raw Packet(queue s)))=None->M.unlock actor(mutex s)=Some released->
   Step s actor(updated s actor(task birth(Legacy(W.StopBegin timing low high)))(mutex_common s released))
 |reacquire:forall s actor birth timing low high previous acquired,
   tasks s actor=Some(task birth(Idle timing low high Reacquiring))->
   Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return previous)->
   M.acquire actor(mutex s)=Some acquired->
   Step s actor(updated s actor(task birth(Idle timing low high UnlockBegin))(mutex_common s acquired))
 |recurrent_invoke:forall s actor birth timing low high raw,
   tasks s actor=Some(task birth(Legacy(W.StopBegin timing low high)))->
   H.invoke bool unit actor H.Get(ref s)=Some raw->
   Step s actor(updated s actor(task birth(Legacy(W.StopWaiting timing low high)))(W.stopped(common s)raw))
 |recurrent_reply:forall s actor birth timing low high answer,
   tasks s actor=Some(task birth(Legacy(W.StopWaiting timing low high)))->
   P.threads(ref s)actor=P.Returned(inl answer)->
   Step s actor(updated s actor(task birth(Legacy(if answer then W.Returning timing low high else W.PopBoundary timing low high)))(common s)).
Inductive Runs:State->list nat->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall before actor mid actors after,Step before actor mid->Runs mid actors after->Runs before(actor::actors)after.

(** No source-selected wake rule is present yet. A Reacquiring initial
    state alone does not establish a reachable notification path. *)
Theorem step_resources before actor after:Step before actor after->
 origins after=origins before /\ drainRef after=drainRef before /\ mainPC after=mainPC before.
Proof. intro Run;destruct Run;repeat split;reflexivity. Qed.
Theorem step_other before actor after:Step before actor after->forall observer,observer<>actor->
 tasks after observer=tasks before observer.
Proof. intro Run;destruct Run;intros observer Different;try reflexivity;apply updated_other;exact Different. Qed.
Theorem tick_authorized s actor t raw event:
 tasks s actor=Some t->StopPending(taskPC t)->
 AW.Fits bool unit(AW.Get bool unit)(P.threads(ref s)actor)->
 P.tick actor(ref s)=Some(raw,event)->
 AW.Fits bool unit(AW.Get bool unit)(P.threads(ref(common_changed s(W.stopped(common s)raw)))actor).
Proof. intros At Pending Fit Tick;eapply AW.ticked;[exact Fit|exact Tick]. Qed.
Theorem invoked_get_fit s actor raw:H.invoke bool unit actor H.Get(ref s)=Some raw->
 AW.Fits bool unit(AW.Get bool unit)(P.threads raw actor).
Proof. intro Invoke;eapply AW.invoked;exact Invoke. Qed.
Theorem unlock_rejoins s actor birth timing low high released:
 tasks(updated s actor(task birth(Legacy(W.StopBegin timing low high)))(mutex_common s released))actor=
 Some(task birth(Legacy(W.StopBegin timing low high))) /\
 W.workers(legacy_view(updated s actor(task birth(Legacy(W.StopBegin timing low high)))(mutex_common s released)))actor=
 Some(W.task birth(W.StopBegin timing low high)).
Proof. split;[apply updated_same|apply view_task;apply updated_same]. Qed.

Section Resources.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma locked_stop_frame s observer actor t raw:
 E.Locked observer hash base gate ds jobs(legacy_view s)->
 E.Locked observer hash base gate ds jobs(legacy_view(updated s actor t(W.stopped(common s)raw))).
Proof. exact(fun Before=>Before). Qed.
Lemma locked_tick_frame s observer raw:
 E.Locked observer hash base gate ds jobs(legacy_view s)->
 E.Locked observer hash base gate ds jobs(legacy_view(common_changed s(W.stopped(common s)raw))).
Proof. exact(fun Before=>Before). Qed.
Theorem acquisition_locked s actor birth timing low high previous acquired:
 A.Valid Packet hash base gate ds jobs(queue s)->
 Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return previous)->
 M.acquire actor(mutex s)=Some acquired->
 E.Locked actor hash base gate ds jobs
  (legacy_view(updated s actor(task birth(Idle timing low high LockedStopBegin))(mutex_common s acquired))).
Proof.
 intros Valid At Acquire.
 exact(E.acquired_locked actor hash base gate ds jobs(legacy_view s)previous acquired Valid At Acquire).
Qed.
Theorem selected_entry_invariant s actor birth timing low high:
 tasks s actor=Some(task birth(Idle timing low high LockedStopPending))->
 E.Locked actor hash base gate ds jobs(legacy_view s)->
 P.threads(ref s)actor=P.Returned(inl false)->
 exists out,Step s actor out /\
 tasks out actor=Some(task birth(Idle timing low high(HeldCount L.ReadyRead))) /\
 L.Invariant Packet actor hash base gate ds jobs(L.mkState Packet(queue out)L.ReadyRead).
Proof.
 intros At Locked FalseReply.
 exists(updated s actor(task birth(Idle timing low high(HeldCount L.ReadyRead)))
  (W.common(HE.entered actor(legacy_view s))));split.
 - apply held_entry;[exact At|apply HE.locked_ready with(hash:=hash)(base:=base)(gate:=gate)(ds:=ds)(jobs:=jobs);assumption].
 - split;[apply updated_same|exact(HE.entered_invariant actor hash base gate ds jobs(legacy_view s)Locked)].
Qed.
End Resources.

Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
(** This projection explicitly targets the EXTENDED runtime. Local branch
    steps stutter; held entry uses HE.held_entry, never C.Step/stutter. *)
Theorem held_entry_extended s actor birth timing low high:
 HE.Ready actor(legacy_view s)->
 HE.Step mode fuel pins ds hash parts base gate jobs(common s)
  (common(updated s actor(task birth(Idle timing low high(HeldCount L.ReadyRead)))
    (W.common(HE.entered actor(legacy_view s))))).
Proof. intro Ready;eapply HE.held_entry with(who:=actor)(s:=legacy_view s);exact Ready. Qed.
Theorem stop_tick_caller s actor raw event:P.tick actor(ref s)=Some(raw,event)->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(W.stopped(common s)raw).
Proof. intro Tick;eapply C.stopping;eapply H.advance;exact Tick. Qed.
Theorem invoke_caller s actor raw:H.invoke bool unit actor H.Get(ref s)=Some raw->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(W.stopped(common s)raw).
Proof. intro Invoke;eapply C.stopping;eapply H.call;exact Invoke. Qed.
Theorem idle_caller s actor operation answer next:
 Q.actors Packet(queue s)actor=Q.Ready(SourceDeferredCallerProgram.Return answer)->
 O.Allowed operation(X.raw Packet(queue s))->O.run operation actor(mutex s)=Some next->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(mutex_common s next).
Proof.
 intros At Allowed Run;eapply E.idle_physical with(s:=legacy_view s)(who:=actor)
  (operation:=operation)(mutex:=next)(answer:=answer);[exact At|exact Allowed|exact Run].
Qed.
Theorem read_local_caller s actor pc after:L.Step Packet actor(L.mkState Packet(queue s)pc)after->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(queue_common s(L.runtime Packet after)).
Proof.
 intro Actual;apply C.scheduler;eapply SourcePromiseCallerAmbient.one.
 - apply A.primitive;exact(L.actual Packet actor hash base gate ds jobs _ _ Actual).
 - unfold SourceSchedulerQueueActorPacketOrigin.records,
    SourceSchedulerQueueActorCounterTicks.scheduler,SourceSchedulerQueueActorCounterTicks.routing.
   rewrite(proj1(proj2(L.stable Packet actor _ _ Actual)));reflexivity.
 - reflexivity.
Qed.
Theorem count_tick_caller s actor raw event next:
 P.tick actor(L.ref Packet(queue s))=Some(raw,event)->
 N.observe_count(X.raw Packet(queue s))raw event=Some next->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(queue_common s(X.refresh Packet(queue s)next)).
Proof.
 intros Tick Observe;apply C.scheduler;eapply SourcePromiseCallerAmbient.one.
 - apply A.primitive;eapply X.count_tick;[exact Tick|exact Observe].
 - reflexivity.
 - reflexivity.
Qed.
Theorem read_resume_caller s actor value:
 Q.actors Packet(queue s)actor=Q.Reading(SourceSchedulerCountReadCaller.Pending L.next)->
 P.threads(L.ref Packet(queue s))actor=P.Returned(inl value)->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(common s)(queue_common s(L.resumed Packet actor(queue s)value)).
Proof.
 intros At Reply.
 apply(read_local_caller s actor L.PendingRead
  (L.mkState Packet(L.resumed Packet actor(queue s)value)(L.ResumeRead value))).
 apply L.resume;assumption.
Qed.
Theorem extended_or_local before actor after:Step before actor after->
 common after=common before \/
 HE.Step mode fuel pins ds hash parts base gate jobs(common before)(common after).
Proof.
 intro Run;destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor t raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor t raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply].
 - left;reflexivity.
 - right;apply HE.primitive;eapply idle_caller with(operation:=O.Request);[exact Returned|exact I|exact Request].
 - right;apply HE.primitive;eapply idle_caller with(operation:=O.Acquire);[exact Returned|exact I|exact Acquire].
 - right;apply HE.primitive;eapply invoke_caller;exact Invoke.
 - right;apply HE.primitive;eapply stop_tick_caller;exact Tick.
 - left;reflexivity.
 - right;eapply HE.held_entry with(who:=actor)(s:=legacy_view s);exact Entry.
 - right;apply HE.primitive;eapply read_local_caller;exact Read.
 - right;apply HE.primitive;eapply read_resume_caller;[exact Pending|exact Reply].
 - right;apply HE.primitive;eapply count_tick_caller;[exact Tick|exact Observe].
 - right;apply HE.primitive;eapply idle_caller with(operation:=O.Wait);[exact Returned|exact Inactive|exact Wait].
 - left;reflexivity.
 - right;apply HE.primitive;eapply idle_caller with(operation:=O.Release);[exact Returned|exact Inactive|exact Unlock].
 - right;apply HE.primitive;eapply idle_caller with(operation:=O.Acquire);[exact Returned|exact I|exact Acquire].
 - right;apply HE.primitive;eapply invoke_caller;exact Invoke.
 - left;reflexivity.
Qed.
Theorem extended_history before actors after:Runs before actors after->exists visits,
 HE.Trace mode fuel pins ds hash parts base gate jobs(common before)visits(common after).
Proof.
 intro Run;induction Run as[s|s actor mid actors out First Rest IH].
 - exists[common s];constructor.
 - destruct IH as[visits Tail];destruct(extended_or_local s actor mid First)as[Same|Actual].
   + exists visits;rewrite<-Same;exact Tail.
   + exists(common s::visits);eapply HE.more;[exact Actual|exact Tail].
Qed.
End Semantics.
End SourceParallelWorkerRefinedFoundation.
Print Assumptions SourceParallelWorkerRefinedFoundation.selected_entry_invariant.
Print Assumptions SourceParallelWorkerRefinedFoundation.held_entry_extended.
Print Assumptions SourceParallelWorkerRefinedFoundation.read_local_caller.
Print Assumptions SourceParallelWorkerRefinedFoundation.extended_history.
