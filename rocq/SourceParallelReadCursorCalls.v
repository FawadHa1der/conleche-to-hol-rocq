(** Cursor and count calls need the physical invariant, not a history
    restricted to the pre-read runtime. This permits nextReady to continue
    after its actual locked count read and wait continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelReadCalls
 SourceParallelRuntimeControlledCursor SourceParallelRuntimeControlledConsume
 SourceParallelCallerMachine SourceSchedulerControlledCursorClaim SourceSchedulerControlledCursorConsume
 SourceSchedulerControlledCounterFrames SourceSchedulerCursorRecordEntry SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorReleaseEntry SourceSchedulerLocalCursor
 SourceSchedulerCursorCalls SourceParallelInstallBody SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelReadCursorCalls.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Section Program.
Context(T:Type).
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem cursor_complete owner before:
 R.Valid T ds hash base gate jobs before->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T before))->
 exists after answer,SourceParallelRuntimeControlledCursor.Call T ds owner before after answer.
Proof.
 intros[Physical Pending]Available.
 destruct(SourceSchedulerControlledCursorClaim.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _
  (proj1 Physical)(proj1(proj2 Physical))Available)as[physical[answer[Claim Ready]]].
 exists(Q.changed T before physical),answer;exists physical;split;[exact Claim|reflexivity].
Qed.
Theorem cursor_bounds owner before after answer:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeControlledCursor.Call T ds owner before after answer->answer<=length ds /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(Q.scheduler T after))owner=
 (answer,SourceSchedulerCursorCalls.next(length ds)answer).
Proof.
 intros[Physical Pending][physical[Claim Frame]].
 pose proof(SourceSchedulerControlledCursorClaim.bounds SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _
  (proj1 Physical)(proj1(proj2 Physical))Claim)as Result.
 rewrite Frame;exact Result.
Qed.
Theorem consume_complete owner before local key:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerLocalCursor.consume owner(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))=Some(local,key)->
 exists after answer,SourceParallelRuntimeControlledConsume.Call T owner key before after answer.
Proof.
 intros[Physical Pending]Ready Take.
 destruct(SourceSchedulerControlledCursorConsume.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _ local key
  (proj1 Physical)(proj1(proj2 Physical))Ready Take)as[physical[answer Consume]].
 exists(Q.changed T before physical),((answer-1)=?0);exists physical;split;[exact Consume|reflexivity].
Qed.
Theorem consume_bounds owner key before after answer:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeControlledConsume.Call T owner key before after answer->key<length ds.
Proof.
 intros[Physical Pending][physical[Consume Frame]].
 destruct(SourceSchedulerControlledCounterFrames.consume SourceParallelInstallBody.Packet owner key _ _ _ Consume)as[local[Take Rest]].
 destruct(SourceSchedulerCursorRecordEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs _(proj1 Physical))as[Publications[Cursor Cells]].
 exact(proj1(proj2(SourceSchedulerLocalCursor.taken(length ds)_ owner local key Cursor Take))).
Qed.
End Program.
End SourceParallelReadCursorCalls.
Print Assumptions SourceParallelReadCursorCalls.cursor_complete.
Print Assumptions SourceParallelReadCursorCalls.consume_complete.
