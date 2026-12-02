(** The actual local cursor consumption and dependency decrement run
    in the common runtime; their returned boolean drives nextReady. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceSchedulerControlledCursorConsume SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerRecordTrace SourceTypedRefGetCall
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordEntry SourceSchedulerControlledCounterFrames SourceSchedulerBlockOwnership
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceParallelRuntimeCleanupState.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledConsume.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call owner key before after answer:=exists physical,
 SourceSchedulerControlledCursorConsume.Call SourceParallelInstallBody.Packet owner key
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical answer /\
 after=changed before physical.
Theorem actual owner key before after answer:Call owner key before after answer->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[physical[Pop Frame]].
 pose proof(SourceSchedulerControlledCursorConsume.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner key _ _ _ Pop)as Primitive.
 pose proof(SourceSchedulerRecordTrace.lift SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Primitive)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem frame owner key before after answer:Call owner key before after answer->
 SourceParallelRuntimeCleanupState.slots T after=SourceParallelRuntimeCleanupState.slots T before /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[physical[Pop Frame]];rewrite Frame;repeat split;reflexivity. Qed.
Theorem complete stride programs prefix owner before local key:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerLocalCursor.consume owner(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))=Some(local,key)->
 exists after answer,Call owner key before after answer.
Proof.
 intros Prefix Ready Take.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 destruct(SourceSchedulerControlledCursorConsume.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _ local key
  (proj1 Valid)(proj1(proj2 Valid))Ready Take)as[physical[answer Consume]].
 exists(changed before physical),((answer-1)=?0);exists physical;split;[exact Consume|reflexivity].
Qed.
Theorem bounds stride programs prefix owner key before after answer:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Call owner key before after answer->key<length ds.
Proof.
 intros Prefix[physical[Consume Frame]].
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 destruct(SourceSchedulerControlledCounterFrames.consume SourceParallelInstallBody.Packet owner key _ _ _ Consume)
  as[local[Take Rest]].
 destruct(SourceSchedulerCursorRecordEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs _(proj1 Valid))
  as[Publications[Cursor Cells]].
 exact(proj1(proj2(SourceSchedulerLocalCursor.taken(length ds)_ owner local key Cursor Take))).
Qed.
Theorem local_block owner key before after answer low high:
 Call owner key before after answer->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))owner=(low,high)->
 key=low /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))owner=(S low,high).
Proof.
 intros[physical[Consume Frame]]Block.
 destruct(SourceSchedulerControlledCounterFrames.consume SourceParallelInstallBody.Packet owner key _ _ _ Consume)
  as[local[Take[Cursor Rest]]].
 unfold SourceSchedulerLocalCursor.consume in Take;rewrite Block in Take.
 destruct(low<?high)eqn:Inside;[|discriminate];injection Take as Local Key;subst local key.
 split;[reflexivity|rewrite Frame;change(SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet physical)owner=(S low,high))].
 rewrite Cursor;cbn[SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.same.
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledConsume.
Print Assumptions SourceParallelRuntimeControlledConsume.actual.
Print Assumptions SourceParallelRuntimeControlledConsume.complete.
Print Assumptions SourceParallelRuntimeControlledConsume.bounds.
Print Assumptions SourceParallelRuntimeControlledConsume.local_block.
