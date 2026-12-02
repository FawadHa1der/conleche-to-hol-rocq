(** The same existing-block call is complete and source-correct after
    any extended-runtime history, including earlier idle count reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelReadCursorCalls SourceParallelRuntimeReadMachine
 SourceParallelReadCalls SourceParallelRuntimeCursorLocal SourceParallelRuntimeControlledConsume
 SourceSchedulerCursorBranches SourceSchedulerLocalCursor SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadCursorLocal.
Module N:=SourceSchedulerNextReadyControl.
Section Program.
Context(T:Type).
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem control owner low high before after ready:
 SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorLocal.Executed T owner low high before after ready->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Cursor)
 [N.SelectLocal;N.Decremented ready](N.mkState(S low)high(if ready then N.Returned(Some low)else N.Stop)).
Proof.
 intros Valid[Block[Inside Consume]].
 pose proof(SourceParallelReadCursorCalls.consume_bounds T ds hash base gate jobs owner low before after ready Valid Consume)as Bound.
 apply Nat.ltb_lt in Bound;eapply SourceSchedulerNextReadyTrace.two.
 - exact(N.local(length ds)low high Inside).
 - unfold N.selected;rewrite Bound;reflexivity.
Qed.
Theorem complete owner low high before:
 SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(SourceParallelReadCalls.scheduler T before)->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorLocal.cursor T before)owner=(low,high)->low<high->
 exists after ready,SourceParallelRuntimeCursorLocal.Executed T owner low high before after ready.
Proof.
 intros Valid Ready Block Inside.
 destruct(SourceSchedulerCursorBranches.local owner(SourceParallelRuntimeCursorLocal.cursor T before)low high Block Inside)as[local[Take Rest]].
 destruct(SourceParallelReadCursorCalls.consume_complete T ds hash base gate jobs owner before local low Valid Ready Take)as[after[answer Consume]].
 exists after,answer;split;[exact Block|split;[exact Inside|exact Consume]].
Qed.
End Program.
End SourceParallelReadCursorLocal.
Print Assumptions SourceParallelReadCursorLocal.control.
Print Assumptions SourceParallelReadCursorLocal.complete.
