(** Both cursor alternatives remain the original concrete operations.
    Their source trace, local block and constructive completion follow
    from validity in the runtime that also includes locked reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelReadCursorLocal SourceParallelReadCursorFresh
 SourceParallelReadCalls SourceParallelRuntimeReadMachine SourceParallelRuntimeCursorBranch
 SourceParallelRuntimeCursorLocal SourceParallelRuntimeCursorFresh SourceSchedulerLocalCursor
 SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerNextReadyControl
 SourceSchedulerNextReadyTrace SourceParallelInstallBody SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadCursorBranch.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module N:=SourceSchedulerNextReadyControl.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem control owner low high before after events choice:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorBranch.Executed T ds owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Cursor)events choice.
Proof.
 intro Valid;unfold SourceParallelRuntimeCursorBranch.Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local[Events Choice]]];subst events choice.
   exact(SourceParallelReadCursorLocal.control T ds hash base gate jobs owner low high before after ready Valid Local).
 - exact(SourceParallelRuntimeCursorFresh.control T ds owner low high before after events choice Run).
Qed.
Theorem block owner low high before after events choice:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorBranch.Executed T ds owner low high before after events choice->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T after)owner=(N.lo choice,N.hi choice).
Proof.
 intro Valid;unfold SourceParallelRuntimeCursorBranch.Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local[Events Choice]]];subst choice;cbn[N.lo N.hi].
   exact(SourceParallelRuntimeCursorLocal.block T owner low high before after ready Local).
 - exact(SourceParallelReadCursorFresh.block T ds hash base gate jobs owner low high before after events choice Valid Run).
Qed.
Theorem complete owner low high before:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T before))->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T before)owner=(low,high)->
 exists after events choice,SourceParallelRuntimeCursorBranch.Executed T ds owner low high before after events choice.
Proof.
 intros Valid Ready Available Block;destruct(low<?high)eqn:Test.
 - assert(Inside:low<high)by(apply Nat.ltb_lt;exact Test).
   destruct(SourceParallelReadCursorLocal.complete T ds hash base gate jobs owner low high before Valid Ready Block Inside)as[after[answer Local]].
   exists after,[N.SelectLocal;N.Decremented answer],(N.mkState(S low)high(if answer then N.Returned(Some low)else N.Stop)).
   unfold SourceParallelRuntimeCursorBranch.Executed;rewrite Test;exists answer;split;[exact Local|split;reflexivity].
 - assert(Empty:high<=low)by(apply Nat.ltb_ge;exact Test).
   destruct(SourceParallelReadCursorFresh.complete T mode fuel pins ds hash parts base gate jobs owner low high before Valid Ready Available Block Empty)
    as[after[events[choice Fresh]]].
   exists after,events,choice;unfold SourceParallelRuntimeCursorBranch.Executed;rewrite Test;exact Fresh.
Qed.
End Program.
End SourceParallelReadCursorBranch.
Print Assumptions SourceParallelReadCursorBranch.control.
Print Assumptions SourceParallelReadCursorBranch.complete.
