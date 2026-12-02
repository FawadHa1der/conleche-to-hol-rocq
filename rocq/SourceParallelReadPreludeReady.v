(** Construct the stop/pop prelude with the concrete caller and mutex
    endpoints needed by a later cursor or idle branch. Read availability
    follows from the actual reply and the pop's stop-reference frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadCalls SourceParallelRuntimeReadMachine
 SourceParallelRuntimeControlledStopRead SourceParallelRuntimeControlledPop SourceSchedulerControlledPop
 SourceParallelRuntimeNextReadyPrelude SourceParallelRuntimeSchedulerFrame SourceParallelCallerMachine
 SourceSchedulerNextReadyControl SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceDeferredCallerProgram SourceTypedRefGetCall
 SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadPreludeReady.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module N:=SourceSchedulerNextReadyControl.
Module AS:=SourceSchedulerQueueActorState.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete stride programs prefix owner low high before previous:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(C.stop T before)->
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=AS.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 exists after events choice answer,
 SourceParallelRuntimeNextReadyPrelude.Executed T ds hash base gate jobs owner low high before after events choice /\
 SourceParallelRuntimeSchedulerFrame.Frame T before after /\
 SourceTypedRefGetCall.Available bool unit owner(C.stop T after) /\
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T after)owner=AS.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T after) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T after))=None.
Proof.
 intros Prefix Available At Free Unowned.
 destruct(Q.stop_complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner before Prefix Available)
  as[read[stopped[Read Ready]]].
 pose proof(SourceParallelRuntimeControlledStopRead.caller T owner before read stopped Read)as Caller.
 assert(Scheduler:Q.scheduler T read=Q.scheduler T before)by(unfold Q.scheduler;rewrite Caller;reflexivity).
 assert(Shared:Q.shared T read=Q.shared T before)by(unfold Q.shared;rewrite Scheduler;reflexivity).
 destruct stopped.
 - exists read,[N.ReadStop true],(N.mkState low high(N.Returned None)),previous;split.
   + exists read,true;split;[exact Read|repeat split;reflexivity].
   + split;[exact(SourceParallelRuntimeSchedulerFrame.stop T owner before read true Read)|split;[exact Ready|]].
     split;[rewrite Scheduler;exact At|split;[rewrite Scheduler;exact Free|rewrite Shared;exact Unowned]].
 - destruct(SourceParallelRuntimeControlledStopRead.actual T mode fuel pins ds hash parts base gate jobs owner before read false Read)as[visits Actual].
   assert(ReadValid:R.Valid T ds hash base gate jobs read).
   { eapply(R.history T mode fuel pins ds hash parts base gate jobs before visits read);[apply R.included;exact Actual|
      exact(R.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)]. }
   assert(ReadUnowned:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T read))=None)by(rewrite Shared;exact Unowned).
   destruct(SourceSchedulerControlledPop.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner(Q.scheduler T read)previous
    (proj1 ReadValid)ltac:(rewrite Scheduler;exact At)ltac:(rewrite Scheduler;exact Free)ReadUnowned)
    as[physical[answer[Pop[PhysicalValid[OutFree[Frame Owner]]]]]].
   pose proof Pop as[old[Start[StartFree[Body Returned]]]].
   set(after:=Q.changed T read physical).
   assert(Call:SourceParallelRuntimeControlledPop.Call T ds hash base gate jobs owner read after answer)
    by(exists physical;split;[exact Pop|reflexivity]).
   exists after,[N.ReadStop false;N.Popped answer],
    (N.mkState low high(match answer with None=>N.Cursor|Some key=>N.Returned(Some key)end)),answer;split.
   + exists read,false;split;[exact Read|exists answer;split;[exact Call|split;reflexivity]].
   + split.
     * eapply SourceParallelRuntimeSchedulerFrame.trans;[exact(SourceParallelRuntimeSchedulerFrame.stop T owner before read false Read)|exact(proj1 Frame)].
     * split;[exact Ready|split;[exact Returned|split;[exact OutFree|exact Owner]]].
Qed.
End Program.
End SourceParallelReadPreludeReady.
Print Assumptions SourceParallelReadPreludeReady.complete.
