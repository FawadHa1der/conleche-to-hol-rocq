(** Compute the physical scheduler update of one selected record instruction.
    There is no assumed ambient step or desired output-record equality: both
    are derived from the actual reference operation and release-frame update.
    This is a source-only draft; native task/atomic identity is still open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourcePromiseRecordInvocation.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceInstallPublicationArray.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution.
From ConLeche Require Import SourceSchedulerQueueActorExecution.
From ConLeche Require Import SourceSchedulerQueueActorRouting.
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import SourceSchedulerGlobalState.
From ConLeche Require Import SourceSchedulerGlobalSteps.
From ConLeche Require Import SourceSchedulerPublicationActivation.
From ConLeche Require Import SourcePublicationFrameHistory.
From ConLeche Require Import SourceDependencyGraph.
From ConLeche Require Import ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseConcreteRecordStep.
Definition installed scheduler key next event frames:=
 SourceSchedulerQueueActorCounterTicks.advanced SourceParallelInstallBody.Packet scheduler None None
  (SourceSchedulerGlobalSteps.published SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet scheduler)key event
   (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)
    (SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key next)frames)None.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)
 (base:SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition run key action scheduler:=
 match nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key with
 |None=>None
 |Some cell=>match SourcePromiseFineRecordAction.run action cell with
  |None=>None
  |Some(next,event)=>match SourcePublicationFrameHistory.activate SourceParallelInstallBody.Packet
    (SourceDependencyGraph.run hash base gate ds jobs)key event
    (SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet scheduler))with
   |None=>None
   |Some frames=>Some(installed scheduler key next event frames)
   end
  end
 end.
Lemma decoded key action scheduler out:run key action scheduler=Some out->
 exists cell next event frames,
 nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some cell /\
 SourcePromiseFineRecordAction.run action cell=Some(next,event) /\
 SourcePublicationFrameHistory.activate SourceParallelInstallBody.Packet
  (SourceDependencyGraph.run hash base gate ds jobs)key event
  (SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet scheduler))=Some frames /\
 out=installed scheduler key next event frames.
Proof.
 unfold run;destruct(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key)as[cell|]eqn:At;[|discriminate].
 destruct(SourcePromiseFineRecordAction.run action cell)as[[next event]|]eqn:Call;[|discriminate].
 destruct(SourcePublicationFrameHistory.activate SourceParallelInstallBody.Packet
  (SourceDependencyGraph.run hash base gate ds jobs)key event
  (SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet scheduler)))as[frames|]eqn:Activate;[|discriminate].
 intro Result;injection Result as Equal;subst out.
 exists cell,next,event,frames;repeat split;assumption||reflexivity.
Qed.
Theorem actual key action scheduler out:run key action scheduler=Some out->
 SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs scheduler out.
Proof.
 intro Call;destruct(decoded key action scheduler out Call)as[cell[next[event[frames[At[Actual[Activate Equal]]]]]]].
 subst out;apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.routing.
 apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.publication.
 - eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourcePromiseFineRecordAction.actual;exact Actual].
 - exact Activate.
Qed.
Theorem records key action scheduler out:run key action scheduler=Some out->
 exists cell next event,
 nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some cell /\
 SourcePromiseFineRecordAction.run action cell=Some(next,event) /\
 SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet out=ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)
  (SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key next.
Proof.
 intro Call;destruct(decoded key action scheduler out Call)as[cell[next[event[frames[At[Actual[Activate Equal]]]]]]].
 subst out;exists cell,next,event;split;[exact At|split;[exact Actual|reflexivity]].
Qed.
Theorem available scheduler key cell action next event:
 SourceSchedulerQueueActorState.Valid SourceParallelInstallBody.Packet hash base gate ds jobs scheduler->
 nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some cell->
 SourcePromiseFineRecordAction.run action cell=Some(next,event)->exists out,run key action scheduler=Some out.
Proof.
 intros Valid At Call.
 assert(Array:SourceInstallPublicationArray.Step SourceParallelInstallBody.Packet(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)(key,event)
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key next)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourcePromiseFineRecordAction.actual;exact Call]. }
 destruct(SourceSchedulerPublicationActivation.available SourceParallelInstallBody.Packet hash base gate ds jobs scheduler key event
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key next)
  Valid Array)as[frames Activate].
 exists(installed scheduler key next event frames);unfold run;rewrite At,Call,Activate;reflexivity.
Qed.
Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem caller_invoke s owner key action scheduler:
 SourcePromiseRecordInvocation.callers action=[owner]->SourcePromiseCallerScheduler.pending s owner=None->
 SourcePromiseFineRecordAction.Allowed(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s))key action->
 run key action(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))=Some scheduler->
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs s
  (SourcePromiseCallerScheduler.recorded s action scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending s)owner(Some key))).
Proof.
 intros Calls Free Ready Call.
 destruct(records key action(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler Call)as[cell[next[event[At[Actual Records]]]]].
 eapply SourcePromiseCallerScheduler.invoke;[exact Calls|exact Free|exact At|exact Ready|exact Actual|eapply actual;exact Call|exact Records].
Qed.
Theorem caller_tick s owner key scheduler:
 run key(SourcePromiseFineRecordAction.Tick owner)(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))=Some scheduler->
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs s(SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Tick owner)scheduler(SourcePromiseCallerScheduler.pending s)).
Proof.
 intro Call;destruct(records key(SourcePromiseFineRecordAction.Tick owner)(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler Call)as[cell[next[event[At[Actual Records]]]]].
 eapply SourcePromiseCallerScheduler.tick;[exact At|exact Actual|eapply actual;exact Call|exact Records].
Qed.
Theorem foreign_invoke s observer owner key action scheduler:
 observer<>owner->SourcePromiseRecordInvocation.callers action=[owner]->SourcePromiseCallerScheduler.pending s owner=None->
 SourcePromiseFineRecordAction.Allowed(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s))key action->
 run key action(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))=Some scheduler->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer s
  (SourcePromiseCallerScheduler.recorded s action scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending s)owner(Some key))).
Proof.
 intros Different Calls Free Ready Call.
 destruct(records key action(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler Call)as[cell[next[event[At[Actual Records]]]]].
 eapply SourcePromiseCallerForeign.invoke;
 [exact Different|exact Calls|exact Free|exact At|exact Ready|exact Actual|eapply actual;exact Call|exact Records].
Qed.
Theorem foreign_tick s observer owner key scheduler:
 run key(SourcePromiseFineRecordAction.Tick owner)(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))=Some scheduler->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer s
  (SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Tick owner)scheduler(SourcePromiseCallerScheduler.pending s)).
Proof.
 intro Call;destruct(records key(SourcePromiseFineRecordAction.Tick owner)(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler Call)as[cell[next[event[At[Actual Records]]]]].
 eapply SourcePromiseCallerForeign.tick;[exact At|exact Actual|eapply actual;exact Call|exact Records].
Qed.
End Semantics.
End Program.
End SourcePromiseConcreteRecordStep.
