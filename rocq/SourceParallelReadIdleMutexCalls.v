(** Construct the actual idle mutex calls from the extended runtime's
    physical invariant. Acquisition derives the absence of a transaction;
    exit either really releases ownership or registers the worker asleep. *)
From ConLeche Require Import Syntax SourceParallelReadCalls SourceParallelRuntimeReadMachine
 SourceParallelRuntimeIdleMutex SourceParallelCallerMachine SourceSchedulerControlledIdleEntry
 SourceSchedulerControlledIdleExit SourceSchedulerQueueActorState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerMutex SourceSchedulerRawDeferredState
 SourceSchedulerIdleMutexActions SourceDeferredCallerProgram SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadIdleMutexCalls.
Module R:=SourceParallelRuntimeReadMachine.
Module C:=SourceParallelCallerMachine.
Module Q:=SourceParallelReadCalls.
Section Program.
Context(T:Type).
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem entry_complete owner before answer:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 exists waiting after,
 SourceParallelRuntimeIdleMutex.Call T SourceSchedulerIdleMutexActions.Request owner before waiting /\
 SourceParallelRuntimeIdleMutex.Call T SourceSchedulerIdleMutexActions.Acquire owner waiting after /\
 R.Held T owner after /\
 SourceSchedulerRawDeferredState.transaction SourceParallelInstallBody.Packet(Q.shared T after)=None /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T after)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 C.stop T after=C.stop T before.
Proof.
 intros[Physical Pending]At Free Unowned.
 destruct(SourceSchedulerControlledIdleEntry.complete SourceParallelInstallBody.Packet hash base gate ds jobs
  (Q.scheduler T before)owner answer Physical At Free Unowned)
  as[waiting[after[Request[Acquire[Valid[Returned[Held[Transaction Inactive]]]]]]]].
 exists(Q.changed T before waiting),(Q.changed T(Q.changed T before waiting)after);split.
 - exists waiting;split;[exact Request|reflexivity].
 - split;[exists after;split;[exact Acquire|reflexivity]|split;[exact Held|split;[exact Transaction|split;[exact Returned|reflexivity]]]].
Qed.
Theorem exit_complete owner before answer sleep:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 R.Held T owner before->
 SourceSchedulerRawDeferredState.transaction SourceParallelInstallBody.Packet(Q.shared T before)=None->
 exists after,
 SourceParallelRuntimeIdleMutex.Call T(SourceSchedulerControlledIdleExit.operation sleep)owner before after /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T after)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T after)=
 SourceSchedulerControlledIdleExit.result_phase sleep /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T after))=None /\
 SourceSchedulerRawDeferredState.transaction SourceParallelInstallBody.Packet(Q.shared T after)=None /\
 C.stop T after=C.stop T before.
Proof.
 intros[Physical Pending]At Held Transaction.
 destruct(SourceSchedulerControlledIdleExit.complete SourceParallelInstallBody.Packet hash base gate ds jobs
  (Q.scheduler T before)owner answer sleep Physical At Held Transaction)
  as[after[Call[Valid[Returned[Phase[Unowned NoTransaction]]]]]].
 exists(Q.changed T before after);split.
 - exists after;split;[exact Call|reflexivity].
 - split;[exact Returned|split;[exact Phase|split;[exact Unowned|split;[exact NoTransaction|reflexivity]]]].
Qed.
End Program.
End SourceParallelReadIdleMutexCalls.
Print Assumptions SourceParallelReadIdleMutexCalls.entry_complete.
Print Assumptions SourceParallelReadIdleMutexCalls.exit_complete.
