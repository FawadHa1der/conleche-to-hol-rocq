(** Source preparation only: not compiled or kernel accepted.
    Lift the reviewed held-count microsteps into the SAME combined worker
    runtime after the ordered mutex/second-stop interval. The additive phase
    map identifies only the new CountBegin with ReadyRead; no old WorkerPC
    is changed. Each count step updates the actual nested scheduler through
    with_queue and retains stop, tasks, origins, drain and main control.
    The initialized path constructs both retained replies: stop=false and
    the actual deferred count. No zero test, wait, unlock, foreign outer-PC
    scheduling, fairness or whole-worker termination is established. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelInstallBody SourceParallelWorkerClaimMachine
 SourceParallelCallerMachine SourceParallelWorkerStopAvailability
 SourceParallelWorkerQueueMutexAvailability SourceParallelWorkerWaitEntryPhases
 SourcePromiseCallerAmbient SourcePromiseCallerScheduler
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorCounterTicks SourceSchedulerRawDeferredState
 SourceSchedulerQueueActorActiveProtocol SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerReadFramedProgress SourceSchedulerMutex
 SourceTypedRefProtocol SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelWorkerHeldCountContinuation.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module A:=SourceSchedulerQueueActorActiveProtocol.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module G:=SourceTypedRefGetCall.
Definition Packet:=SourceParallelInstallBody.Packet.

Lemma queue_same s:E.with_queue s(W.scheduler s)=s.
Proof.
 assert(Caller:SourcePromiseCallerAmbient.scheduled(W.caller s)(W.scheduler s)=W.caller s).
 { apply SourcePromiseCallerAmbient.same. }
 unfold E.with_queue,E.with_common,W.queued;rewrite Caller,C.same;destruct s;reflexivity.
Qed.
Lemma queue_twice s first second:E.with_queue(E.with_queue s first)second=E.with_queue s second.
Proof. reflexivity. Qed.

Inductive Phase:=Outer(phase:E.Phase)|Reading(phase:L.Phase).
Record State:=state{runtime:W.State;phase:Phase}.
Definition embedded_phase phase:=match phase with E.CountBegin=>Reading L.ReadyRead|other=>Outer other end.
Definition embed(s:E.State):=state(E.runtime s)(embedded_phase(E.phase s)).
Definition Frames before after:=
 S.reference after=S.reference before /\ W.workers after=W.workers before /\
 W.origins after=W.origins before /\ W.drainRef after=W.drainRef before /\ W.mainPC after=W.mainPC before /\
 C.live W.Value(W.common after)=C.live W.Value(W.common before) /\
 C.self W.Value(W.common after)=C.self W.Value(W.common before) /\
 C.counters W.Value(W.common after)=C.counters W.Value(W.common before) /\
 SourcePromiseCallerScheduler.pending(W.caller after)=SourcePromiseCallerScheduler.pending(W.caller before).
Lemma queue_frames s queue:Frames s(E.with_queue s queue).
Proof. repeat split;reflexivity. Qed.

Section Selected.
Variable who:nat.
Definition Invariant hash base gate ds jobs s:=match phase s with
 |Outer _=>False
 |Reading pc=>L.Invariant Packet who hash base gate ds jobs(L.mkState Packet(W.scheduler(runtime s))pc)end.

(** The local premise is exactly a real held-read primitive. It is not a
    completed read endpoint. The setter changes the physical scheduler
    carried inside the existing worker state, including its count ref. *)
Inductive ReadStep:State->State->Prop:=
 |read_step:forall s pc after,
   L.Step Packet who(L.mkState Packet(W.scheduler s)pc)after->
   ReadStep(state s(Reading pc))
    (state(E.with_queue s(L.runtime Packet after))(Reading(L.phase Packet after))).
Theorem read_actual hash base gate ds jobs before after:ReadStep before after->
 X.Step Packet hash base gate ds jobs(W.scheduler(runtime before))(W.scheduler(runtime after)).
Proof. intro Run;destruct Run as[s pc out Actual];exact(L.actual Packet who hash base gate ds jobs _ _ Actual). Qed.
Theorem read_preserved hash base gate ds jobs before after:ReadStep before after->
 Invariant hash base gate ds jobs before->Invariant hash base gate ds jobs after.
Proof.
 intro Run;destruct Run as[s pc out Actual];intro Before.
 change(L.Invariant Packet who hash base gate ds jobs
  (L.mkState Packet(L.runtime Packet out)(L.phase Packet out))).
 destruct out;exact(L.one Packet who hash base gate ds jobs _ _ Actual Before).
Qed.
Theorem read_frames before after:ReadStep before after->Frames(runtime before)(runtime after).
Proof. intro Run;destruct Run;apply queue_frames. Qed.
Theorem read_stable before after:ReadStep before after->
 SourceSchedulerReadFramedProgress.Stable Packet
  (Q.shared Packet(W.scheduler(runtime before)))(Q.shared Packet(W.scheduler(runtime after))).
Proof. intro Run;destruct Run as[s pc out Actual];exact(L.stable Packet who _ _ Actual). Qed.
Theorem read_other before after:ReadStep before after->forall observer,observer<>who->
 Q.actors Packet(W.scheduler(runtime after))observer=Q.actors Packet(W.scheduler(runtime before))observer.
Proof. intro Run;destruct Run as[s pc out Actual];exact(L.other_local Packet who _ _ Actual). Qed.

Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Inductive Step:State->State->Prop:=
 |outer:forall before after,E.Step who ds hash base gate jobs sharedId noMark before after->Step(embed before)(embed after)
 |count:forall before after,ReadStep before after->Step before after.
Inductive Runs:nat->State->State->Prop:=
 |done:forall s,Runs 0 s s
 |more:forall n before middle after,Step before middle->Runs n middle after->Runs(S n)before after.
Theorem append n before middle m after:Runs n before middle->Runs m middle after->Runs(n+m)before after.
Proof.
 intro Run;induction Run as[s|n s middle out First Rest IH];intro Tail;
 [exact Tail|cbn;eapply more;[exact First|apply IH;exact Tail]].
Qed.
Theorem outer_history n before after:E.Runs who ds hash base gate jobs sharedId noMark n before after->
 Runs n(embed before)(embed after).
Proof.
 intro Run;induction Run as[s|n s middle out First Rest IH];[constructor|].
 eapply more;[apply outer;exact First|exact IH].
Qed.
Theorem accepted_prefix before actors after:W.Runs ds hash base gate jobs sharedId noMark before actors after->
 Runs(length actors)(embed(E.state before E.OldPrefix))(embed(E.state after E.OldPrefix)).
Proof.
 intro History;apply outer_history.
 exact(E.old_prefix who ds hash base gate jobs sharedId noMark before actors after History).
Qed.
Theorem read_history n before after:L.Runs Packet who n before after->forall s,
 W.scheduler s=L.runtime Packet before->
 Runs n(state s(Reading(L.phase Packet before)))
  (state(E.with_queue s(L.runtime Packet after))(Reading(L.phase Packet after))).
Proof.
 intro Run;induction Run as[local|n local middle out First Rest IH];intros s Queue.
 - rewrite<-Queue,queue_same;constructor.
 - eapply more.
   + apply count;eapply read_step with(after:=middle).
     rewrite Queue;destruct local;exact First.
   + rewrite<-(queue_twice s(L.runtime Packet middle)(L.runtime Packet out)).
     apply IH;reflexivity.
Qed.

(** Lift the already constructed microstep path, retaining all outer
    fields and the exact physical reply. Ordinary active-call protocol is
    restored at DoneRead because the selected queue local has returned. *)
Theorem complete s:
 Invariant hash base gate ds jobs(state s(Reading L.ReadyRead))->exists n out value,
 n<=9 /\ Runs n(state s(Reading L.ReadyRead))(state out(Reading(L.DoneRead value))) /\
 Invariant hash base gate ds jobs(state out(Reading(L.DoneRead value))) /\
 P.threads(L.ref Packet(W.scheduler out))who=P.Returned(inl value) /\
 Frames s out /\ A.Valid Packet(W.scheduler out) /\
 X.Runs Packet hash base gate ds jobs(W.scheduler s)(W.scheduler out) /\
 SourceSchedulerReadFramedProgress.Stable Packet(Q.shared Packet(W.scheduler s))(Q.shared Packet(W.scheduler out)) /\
 (forall observer,observer<>who->Q.actors Packet(W.scheduler out)observer=Q.actors Packet(W.scheduler s)observer).
Proof.
 intro Before.
 destruct(L.complete Packet who hash base gate ds jobs(W.scheduler s)Before)
  as[n[queue[value[Bound[Read[After[Reply[Physical[Stable Others]]]]]]]]].
 exists n,(E.with_queue s queue),value;split;[exact Bound|split].
 - exact(read_history n _ _ Read s eq_refl).
 - split;[exact After|split;[exact Reply|split;[apply queue_frames|split]]].
   + exact(L.returned_protocol Packet who hash base gate ds jobs queue value After).
   + split;[exact Physical|split;assumption].
Qed.

Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem read_caller before after:ReadStep before after->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(W.common(runtime before))(W.common(runtime after)).
Proof.
 intro Run;destruct Run as[s pc out Actual];apply C.scheduler.
 eapply SourcePromiseCallerAmbient.one with(before:=W.scheduler s)(after:=L.runtime Packet out).
 - apply SourceSchedulerQueueActorAmbientExecution.primitive.
   exact(L.actual Packet who hash base gate ds jobs _ _ Actual).
 - unfold SourceSchedulerQueueActorPacketOrigin.records,
    SourceSchedulerQueueActorCounterTicks.scheduler,SourceSchedulerQueueActorCounterTicks.routing.
   apply f_equal;apply f_equal.
   exact(proj1(proj2(L.stable Packet who _ _ Actual))).
 - reflexivity.
Qed.
(** End-to-end only for this bounded interval. The actual acquisition
    condition remains explicit; neither acquisition fairness nor a false
    stop answer is assumed. The false case constructs the count endpoint
    from the initialized ordered prefix and exposes both retained replies. *)
Theorem initialized_count stride programs actors s birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s who=Some(W.task birth(W.WaitBoundary timing low high))->
 exists requested,M.begin who(B.mutex s)=Some requested /\
 forall acquired,M.acquire who requested=Some acquired->exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 Runs(5+length events)(embed(E.state s E.OldPrefix))
  (embed(E.branch who(E.with_stop(E.with_mutex(E.with_mutex s requested)acquired)raw)answer)) /\
 (answer=false->exists n out value,
  n<=9 /\ 5+length events+n<=19 /\
  Runs(5+length events+n)(embed(E.state s E.OldPrefix))(state out(Reading(L.DoneRead value))) /\
  Invariant hash base gate ds jobs(state out(Reading(L.DoneRead value))) /\
  P.threads(S.reference out)who=P.Returned(inl false) /\
  P.threads(L.ref Packet(W.scheduler out))who=P.Returned(inl value) /\
  W.workers out who=Some(W.task birth(W.WaitBoundary timing low high)) /\
  Frames(E.runtime(E.branch who(E.with_stop(E.with_mutex(E.with_mutex s requested)acquired)raw)false))out /\
  A.Valid Packet(W.scheduler out)).
Proof.
 intros History At.
 destruct(E.initialized_ordered who ds hash base gate jobs sharedId noMark mode fuel pins parts
  stride programs actors s birth timing low high History At)as[requested[Request Continue]].
 exists requested;split;[exact Request|intros acquired Acquire].
 destruct(Continue acquired Acquire)as[events[raw[answer[Call[Bound[Entry[Locked Ready]]]]]]].
 pose proof(outer_history _ _ _ Entry)as Prefix.
 exists events,raw,answer;split;[exact Call|split;[exact Bound|split;[exact Prefix|]]].
 intro FalseReply;subst answer.
 set(start:=E.runtime(E.branch who(E.with_stop(E.with_mutex(E.with_mutex s requested)acquired)raw)false)).
 assert(Start:Invariant hash base gate ds jobs(state start(Reading L.ReadyRead)))by(exact(Ready eq_refl)).
 destruct(complete start Start)as[n[out[value[CountBound[Read[After[CountReply[Frame[Protocol Rest]]]]]]]]].
 assert(StopReply:P.threads(S.reference out)who=P.Returned(inl false)).
 { rewrite(proj1 Frame);destruct Call as[middle[Invoke[Ticks Retained]]];exact Retained. }
 assert(Origin:W.workers out who=Some(W.task birth(W.WaitBoundary timing low high))).
 { rewrite(proj1(proj2 Frame));exact At. }
 exists n,out,value;split;[exact CountBound|split;[lia|split]].
 - eapply append;[exact Prefix|exact Read].
 - split;[exact After|split;[exact StopReply|split;[exact CountReply|split;[exact Origin|split;assumption]]]].
Qed.
End Semantics.
End Program.
End Selected.
End SourceParallelWorkerHeldCountContinuation.
Print Assumptions SourceParallelWorkerHeldCountContinuation.read_actual.
Print Assumptions SourceParallelWorkerHeldCountContinuation.read_preserved.
Print Assumptions SourceParallelWorkerHeldCountContinuation.read_caller.
Print Assumptions SourceParallelWorkerHeldCountContinuation.complete.
Print Assumptions SourceParallelWorkerHeldCountContinuation.initialized_count.
