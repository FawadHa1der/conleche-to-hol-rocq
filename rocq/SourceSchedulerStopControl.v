(** Literal stop synchronization with explicit waiting interleavings.
    Foreign scheduler instructions may execute between request/acquisition;
    they retain the caller's actor, mutex phase and publication records.
    No eventual acquisition, fairness or lock-release oracle is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorMutexProtocol SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs
 SourceSchedulerRawDeferredState SourceDeferredCallerProgram SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerRecordTrace SourceSchedulerControlledStopNotify.
Unset Implicit Arguments.
Module SourceSchedulerStopControl.
Inductive Control:=Request|Acquiring|Release|Notify|Done.
Section Payload.
Context(V:Type).
Record State:=state{physical:SourceSchedulerQueueActorState.State V;control:Control}.
Definition mutex s:=SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s).
Definition Ready who s:=exists answer,SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer).
Definition Inactive s:=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s)))=None.
Definition Safe s:=match control s with
 |Release=>Inactive(physical s)
 |Done=>forall observer,SourceSchedulerMutex.threads(mutex(physical s))observer<>SourceSchedulerMutex.Sleeping
 |_=>True end.
Section Program.
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Syntax.Declaration)(jobs who:nat).
Inductive Step:State->State->Prop:=
 |request:forall s next,Ready who s->SourceSchedulerMutex.begin who(mutex s)=Some next->
   Step(state s Request)(state(SourceSchedulerQueueActorIdleMutex.apply_mutex V s next)Acquiring)
 |acquire:forall s next,Ready who s->SourceSchedulerMutex.acquire who(mutex s)=Some next->
   Step(state s Acquiring)(state(SourceSchedulerQueueActorIdleMutex.apply_mutex V s next)Release)
 |release:forall s next,Ready who s->SourceSchedulerMutex.unlock who(mutex s)=Some next->
   Step(state s Release)(state(SourceSchedulerQueueActorIdleMutex.apply_mutex V s next)Notify)
 |notify:forall s,Ready who s->Step(state s Notify)
   (state(SourceSchedulerQueueActorIdleMutex.apply_mutex V s(SourceSchedulerMutex.notify_all(mutex s)))Done)
 |foreign:forall s out,
   SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out->
   SourceSchedulerQueueActorPacketOrigin.records V out=SourceSchedulerQueueActorPacketOrigin.records V s->
   SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.actors V s who->
   SourceSchedulerMutex.threads(mutex out)who=SourceSchedulerMutex.threads(mutex s)who->
   Step(state s Acquiring)(state out Acquiring).
Theorem one before after:Step before after->SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs(physical before)->Safe before->
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs(physical before)(physical after) /\
 Safe after /\ SourceSchedulerQueueActorPacketOrigin.records V(physical after)=SourceSchedulerQueueActorPacketOrigin.records V(physical before).
Proof.
 intros Run Valid Before;destruct Run as[s next [answer Actor]Call|s next [answer Actor]Call|s next [answer Actor]Call|s[answer Actor]|s out Actual Records Actor Thread];cbn[physical control Safe]in *.
 - split;[eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Request)(who:=who)(answer:=answer);[exact Actor|exact I|exact Call]|split;[exact I|reflexivity]].
 - split;[eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Acquire)(who:=who)(answer:=answer);[exact Actor|exact I|exact Call]|split;[|reflexivity]].
   exact(proj1(SourceSchedulerIdleMutexFacts.before_acquire V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)who next
    (SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s(proj1 Valid))Call)).
 - split;[eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Release)(who:=who)(answer:=answer);[exact Actor|exact Before|exact Call]|split;[exact I|reflexivity]].
 - split;[eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.NotifyAll)(who:=who)(answer:=answer);[exact Actor|exact I|reflexivity]|split;[|reflexivity]].
   intro observer;change(SourceSchedulerMutex.threads(SourceSchedulerMutex.notify_all(mutex s))observer<>SourceSchedulerMutex.Sleeping).
   cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.threads];destruct(SourceSchedulerMutex.threads(mutex s)observer);discriminate.
 - split;[exact Actual|split;[exact I|exact Records]].
Qed.
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history before after:Runs before after->SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs(physical before)->Safe before->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs(physical before)(physical after) /\ Safe after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Valid Before.
 - split;[constructor|exact Before].
 - destruct(one _ _ First Valid Before)as[Actual[Middle Records]].
   destruct(IH(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs _ _ Actual Valid)Middle)as[Tail Final].
   split;[eapply SourceSchedulerRecordTrace.ambient_more;[exact Actual|exact Records|exact Tail]|exact Final].
Qed.
Definition Call before after:=Runs(state before Request)(state after Done).
Theorem actual before after:Call before after->SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs before after /\
 (forall observer,SourceSchedulerMutex.threads(mutex after)observer<>SourceSchedulerMutex.Sleeping).
Proof. intros Run Valid;exact(history _ _ Run Valid I). Qed.
End Program.
End Payload.
End SourceSchedulerStopControl.
Print Assumptions SourceSchedulerStopControl.actual.
