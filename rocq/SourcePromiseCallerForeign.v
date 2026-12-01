(** Foreign caller instructions carry their real pending-call updates.
    The suspended observer cannot invoke or consume another call here;
    runtime ticks remain available to every thread. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseForeignScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourcePromiseRecordInvocation SourceParallelInstallBody
 SourceInstallCallerControl SourceInstallPublicationControl SourceTypedRefProtocol SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPacketOrigin ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCallerForeign.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Inductive Step:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |unchanged:forall s out,SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs observer(SourcePromiseCallerScheduler.shared s)out->
   SourcePromiseFineSchedulerExecution.records out=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s)->Step s(SourcePromiseCallerScheduler.state out(SourcePromiseCallerScheduler.pending s))
 |invoke:forall s actor key cell action next event scheduler,observer<>actor->
   SourcePromiseRecordInvocation.callers action=[actor]->SourcePromiseCallerScheduler.pending s actor=None->
   nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->SourcePromiseFineRecordAction.Allowed(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s))key action->
   SourcePromiseFineRecordAction.run action cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key next->
   Step s(SourcePromiseCallerScheduler.recorded s action scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending s)actor(Some key)))
 |tick:forall s actor key cell next event scheduler,
   nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->SourcePromiseFineRecordAction.run(SourcePromiseFineRecordAction.Tick actor)cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key next->
   Step s(SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Tick actor)scheduler(SourcePromiseCallerScheduler.pending s))
 |returned:forall s actor key cell reply,observer<>actor->SourcePromiseCallerScheduler.pending s actor=Some key->
   nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)actor=SourceTypedRefProtocol.Returned reply->
   Step s(SourcePromiseCallerScheduler.resumed s actor).
Theorem actual before after:Step before after->SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Run;destruct Run as[s out Foreign Records|s actor key cell action next event scheduler Different Calls Free At Allowed Call Physical Records|
 s actor key cell next event scheduler At Call Physical Records|s actor key cell reply Different Pending At Reply].
 - apply SourcePromiseCallerScheduler.unchanged;[eapply SourcePromiseForeignScheduler.actual;exact Foreign|exact Records].
 - eapply SourcePromiseCallerScheduler.invoke;[exact Calls|exact Free|exact At|exact Allowed|exact Call|exact Physical|exact Records].
 - eapply SourcePromiseCallerScheduler.tick;[exact At|exact Call|exact Physical|exact Records].
 - eapply SourcePromiseCallerScheduler.returned;[exact Pending|exact At|exact Reply].
Qed.
Lemma foreign_action actor action:observer<>actor->SourcePromiseRecordInvocation.callers action=[actor]->SourcePromiseForeignScheduler.Foreign observer action.
Proof.
 intros Different Calls;destruct action;cbn[SourcePromiseRecordInvocation.callers]in Calls;try discriminate;
 injection Calls as Equal;subst actor;exact Different.
Qed.
Theorem shared before after:Step before after->SourcePromiseCallerScheduler.shared after=SourcePromiseCallerScheduler.shared before \/
 SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs observer(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after).
Proof.
 intro Run;destruct Run as[s out Foreign Records|s actor key cell action next event scheduler Different Calls Free At Allowed Call Physical Records|
 s actor key cell next event scheduler At Call Physical Records|s actor key cell reply Different Pending At Reply].
 - right;exact Foreign.
 - right;eapply SourcePromiseForeignScheduler.record;[eapply foreign_action;[exact Different|exact Calls]|exact At|exact Allowed|exact Call|exact Physical|exact Records].
 - right;eapply SourcePromiseForeignScheduler.record;[exact I|exact At|exact I|exact Call|exact Physical|exact Records].
 - left;reflexivity.
Qed.
Theorem pending before after:Step before after->SourcePromiseCallerScheduler.pending after observer=SourcePromiseCallerScheduler.pending before observer.
Proof.
 intro Run;destruct Run;try reflexivity;apply SourceInstallCallerControl.other;exact H.
Qed.
End Program.
End SourcePromiseCallerForeign.
