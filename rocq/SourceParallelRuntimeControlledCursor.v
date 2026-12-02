(** The actual shared cursor claim is lifted into the common runtime.
    Its source callback fixes the returned old cursor and 64-record block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerControlledCursorClaim SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerRecordTrace SourceTypedRefGetCall
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceParallelRuntimeCleanupState.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledCursor.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call owner before after answer:=exists physical,
 SourceSchedulerControlledCursorClaim.Call SourceParallelInstallBody.Packet(length ds)owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical answer /\
 after=changed before physical.
Theorem actual owner before after answer:Call owner before after answer->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[physical[Pop Frame]].
 pose proof(SourceSchedulerControlledCursorClaim.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _ Pop)as Primitive.
 pose proof(SourceSchedulerRecordTrace.lift SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Primitive)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem frame owner before after answer:Call owner before after answer->
 SourceParallelRuntimeCleanupState.slots T after=SourceParallelRuntimeCleanupState.slots T before /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[physical[Pop Frame]];rewrite Frame;repeat split;reflexivity. Qed.
Theorem complete stride programs prefix owner before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))->
 exists after answer,Call owner before after answer.
Proof.
 intros Prefix Available.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 destruct(SourceSchedulerControlledCursorClaim.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _
  (proj1 Valid)(proj1(proj2 Valid))Available)as[physical[answer[Claim Ready]]].
 exists(changed before physical),answer;exists physical;split;[exact Claim|reflexivity].
Qed.
Theorem bounds stride programs prefix owner before after answer:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Call owner before after answer->answer<=length ds /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))owner=
 (answer,SourceSchedulerCursorCalls.next(length ds)answer).
Proof.
 intros Prefix[physical[Claim Frame]].
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 pose proof(SourceSchedulerControlledCursorClaim.bounds SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _
  (proj1 Valid)(proj1(proj2 Valid))Claim)as Result.
 rewrite Frame;exact Result.
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledCursor.
Print Assumptions SourceParallelRuntimeControlledCursor.actual.
Print Assumptions SourceParallelRuntimeControlledCursor.complete.
Print Assumptions SourceParallelRuntimeControlledCursor.bounds.
