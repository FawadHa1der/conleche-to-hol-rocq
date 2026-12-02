(** nextReady's existing-block branch uses the actual decrement reply.
    Local cursor movement, source control and common runtime execution
    are derived together from that literal call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledConsume
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourcePromiseCallerPhysical
 SourceSchedulerCursorRecordEntry SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerLocalCursor SourceSchedulerCursorBranches SourceSchedulerNextReadyControl
 SourceSchedulerNextReadyTrace SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeCursorLocal.
Section Result.
Context(T:Type).
Definition cursor s:=SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T s)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Executed owner low high before after ready:=
 SourceSchedulerLocalCursor.blocks(cursor before)owner=(low,high) /\ low<high /\
 SourceParallelRuntimeControlledConsume.Call T owner low before after ready.
Theorem actual owner low high before after ready:Executed owner low high before after ready->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[Block[Inside Consume]].
 exact(SourceParallelRuntimeControlledConsume.actual T mode fuel pins ds hash parts base gate jobs owner low before after ready Consume).
Qed.
Theorem block owner low high before after ready:Executed owner low high before after ready->
 SourceSchedulerLocalCursor.blocks(cursor after)owner=(S low,high).
Proof.
 intros[Block[Inside Consume]].
 exact(proj2(SourceParallelRuntimeControlledConsume.local_block T owner low before after ready low high Consume Block)).
Qed.
Theorem control stride programs prefix owner low high before after ready:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after ready->
 SourceSchedulerNextReadyTrace.Runs(length ds)
 (SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Cursor)
 [SourceSchedulerNextReadyControl.SelectLocal;SourceSchedulerNextReadyControl.Decremented ready]
 (SourceSchedulerNextReadyControl.mkState(S low)high
  (if ready then SourceSchedulerNextReadyControl.Returned(Some low)else SourceSchedulerNextReadyControl.Stop)).
Proof.
 intros Prefix[Block[Inside Consume]].
 pose proof(SourceParallelRuntimeControlledConsume.bounds T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner low before after ready Prefix Consume)as Bound.
 apply Nat.ltb_lt in Bound.
 eapply SourceSchedulerNextReadyTrace.two.
 - exact(SourceSchedulerNextReadyControl.local(length ds)low high Inside).
 - unfold SourceSchedulerNextReadyControl.selected;rewrite Bound;reflexivity.
Qed.
Theorem complete stride programs prefix owner low high before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerLocalCursor.blocks(cursor before)owner=(low,high)->low<high->
 exists after ready,Executed owner low high before after ready.
Proof.
 intros Prefix Ready Block Inside.
 destruct(SourceSchedulerCursorBranches.local owner(cursor before)low high Block Inside)as[local[Take Rest]].
 destruct(SourceParallelRuntimeControlledConsume.complete T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner before local low Prefix Ready Take)as[after[answer Consume]].
 exists after,answer;split;[exact Block|split;[exact Inside|exact Consume]].
Qed.
End Program.
End Result.
End SourceParallelRuntimeCursorLocal.
Print Assumptions SourceParallelRuntimeCursorLocal.control.
Print Assumptions SourceParallelRuntimeCursorLocal.complete.
