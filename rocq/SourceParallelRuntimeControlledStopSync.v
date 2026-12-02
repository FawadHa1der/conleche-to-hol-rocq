(** stopWorkers' synchronization prefix sets the actual stop reference
    before locking/unlocking the scheduler mutex and notifying all sleepers.
    This finite uncontended path does not resolve promises or join tasks;
    those remaining source effects must be executed by the enclosing control. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceParallelRuntimeControlledStopFlag SourceParallelRuntimeControlledStopNotify SourceTypedRefProtocol
 SourcePromiseCallerPhysical SourceSchedulerQueueActorState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceParallelInstallBody SourceParallelRuntimeReferences SourceTypedRefGetCall
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledStopSync.
Section Result.
Context(T:Type).
Definition Executed owner before after:=exists flagged,
 SourceParallelRuntimeControlledStopFlag.Call T owner before flagged /\
 SourceParallelRuntimeControlledStopNotify.Call T owner flagged after.
Theorem stopped owner before after:Executed owner before after->
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.stop T after)=Some true /\
 (forall observer,SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet observer
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))<>SourceSchedulerMutex.Sleeping).
Proof.
 intros[flagged[Flag Notify]];split.
 - destruct(SourceParallelRuntimeControlledStopNotify.frame T owner _ _ Notify)as[_[Stop _]].
   rewrite Stop;exact(proj1(SourceParallelRuntimeControlledStopFlag.written T owner _ _ Flag)).
 - exact(SourceParallelRuntimeControlledStopNotify.wakes T owner _ _ Notify).
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner before after->exists visits,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[flagged[Flag Notify]].
 destruct(SourceParallelRuntimeControlledStopFlag.actual T mode fuel pins ds hash parts base gate jobs owner _ _ Flag)as[first First].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
 destruct(SourceParallelRuntimeControlledStopNotify.actual T mode fuel pins ds hash parts base gate jobs stride programs joined owner _ _ Initialized Notify)as[last Last].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
Theorem complete stride programs prefix owner before answer:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free
 (SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))=None->
 exists after visits,Executed owner before after /\
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.stop T after)=Some true /\
 (forall observer,SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet observer
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))<>SourceSchedulerMutex.Sleeping).
Proof.
 intros Prefix Available Actor Phase Free.
 destruct(SourceParallelRuntimeReferences.stop_initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as[value Good].
 destruct(SourceParallelRuntimeControlledStopFlag.complete T owner before value Good Available)as[flagged[Flag[Ready Stopped]]].
 pose proof(SourceParallelRuntimeControlledStopFlag.caller T owner before flagged Flag)as Caller.
 destruct(SourceParallelRuntimeControlledStopNotify.complete T owner flagged answer
  ltac:(rewrite Caller;exact Actor)ltac:(rewrite Caller;exact Phase)ltac:(rewrite Caller;exact Free))as[after Notify].
 assert(Run:Executed owner before after)by(exists flagged;split;assumption).
 destruct(actual stride programs prefix owner before after Prefix Run)as[visits Actual].
 exists after,visits;split;[exact Run|split;[exact Actual|exact(stopped owner before after Run)]].
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledStopSync.
Print Assumptions SourceParallelRuntimeControlledStopSync.stopped.
Print Assumptions SourceParallelRuntimeControlledStopSync.actual.

Print Assumptions SourceParallelRuntimeControlledStopSync.complete.
