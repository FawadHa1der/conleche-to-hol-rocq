(** One literal nextReady iteration, including its source-selected idle
    branch. The outcome is a returned record, the next recursive stop
    test, or a real sleeping wait. This is not a termination theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelReadNextReadyReady SourceParallelReadNextReadyCursor
 SourceParallelRuntimeNextReadyCursor SourceParallelRuntimeCursorBranch SourceParallelRuntimeCursorFresh
 SourceParallelReadIdlePath SourceParallelReadIdleControl SourceParallelReadCalls SourceParallelRuntimeReadMachine
 SourceParallelCallerMachine SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace
 SourceSchedulerNextReadyIdleTrace SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordTicks
 SourceSchedulerLocalCursor SourceSchedulerMutex SourceDeferredCallerProgram SourceTypedRefGetCall SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyCycle.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module N:=SourceSchedulerNextReadyControl.
Module I:=SourceParallelReadIdleControl.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Module C:=SourceParallelCallerMachine.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Executed owner low high before:C.State T->list N.Event->N.State->Prop:=
 |returned:forall after events next answer,
  SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events next->
  N.phase next=N.Returned answer->Executed owner low high before after events next
 |retry:forall after events next,
  SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events next->
  N.phase next=N.Stop->Executed owner low high before after events next
 |idle:forall middle after first lastLow lastHigh stopped count,
  SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before middle first
   (N.mkState lastLow lastHigh N.Request)->
  I.Runs T ds hash base gate jobs owner(N.mkState lastLow lastHigh N.Request)middle
   (IT.events stopped count)(IT.endpoint lastLow lastHigh count)after->
  Executed owner low high before after(first++IT.events stopped count)(IT.endpoint lastLow lastHigh count).
Theorem cursor_cases owner low high before after events next:
 SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events next->
 (exists answer,N.phase next=N.Returned answer) \/ N.phase next=N.Stop \/ N.phase next=N.Request.
Proof.
 intro Run;destruct Run as[after events answer Prelude|middle after first last choice Prelude Cursor].
 - left;exists answer;reflexivity.
 - unfold SourceParallelRuntimeCursorBranch.Executed in Cursor;destruct(low<?high).
   + destruct Cursor as[ready[Local[Events Choice]]];subst choice;destruct ready;[left;exists(Some low);reflexivity|right;left;reflexivity].
   + destruct Cursor as[Block[Empty[claimed[key[Claim Branch]]]]];destruct(key<?length ds).
     * destruct Branch as[ready[Local[Events Choice]]];subst choice;destruct ready;[left;exists(Some key);reflexivity|right;left;reflexivity].
     * destruct Branch as[Skip[Events Choice]];subst choice;right;right;reflexivity.
Qed.
Theorem actual owner low high before after events next:
 Executed owner low high before after events next->exists visits,
 R.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run.
 - destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[visits Actual];exists visits;apply R.included;exact Actual.
 - destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[visits Actual];exists visits;apply R.included;exact Actual.
 - destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[firstVisits First].
   destruct(I.runtime T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ H0)as[lastVisits Last].
   eapply Q.append;[apply R.included;exact First|exact Last].
Qed.
Theorem control stride programs prefix owner low high before after events next:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events next->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Stop)events next.
Proof.
 intros Prefix Run;destruct Run.
 - exact(SourceParallelReadNextReadyCursor.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
 - exact(SourceParallelReadNextReadyCursor.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
 - eapply SourceSchedulerNextReadyTrace.append.
   + exact(SourceParallelReadNextReadyCursor.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
   + eapply I.control;exact H0.
Qed.
Theorem complete stride programs prefix owner low high before previous:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(C.stop T before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T before))->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T before)owner=(low,high)->
 exists after events next,Executed owner low high before after events next.
Proof.
 intros Prefix Stop At Free Unowned Count Cursor Block.
 destruct(SourceParallelReadNextReadyReady.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before previous
  Prefix Stop At Free Unowned Count Cursor Block)as[middle[first[next[answer[First[MiddleStop[MiddleAt[MiddleFree[MiddleOwner[MiddleBlock MiddleAvailable]]]]]]]]]].
 destruct(cursor_cases owner low high before middle first next First)as[[result Returned]|[Again|Request]].
 - exists middle,first,next;eapply returned;[exact First|exact Returned].
 - exists middle,first,next;apply retry;[exact First|exact Again].
 - destruct next as[lastLow lastHigh phase];cbn[N.phase]in Request;subst phase.
   destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ First)as[visits Runtime].
   destruct(Q.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _
    (R.included T mode fuel pins ds hash parts base gate jobs _ _ _ Runtime))as[joined Initialized].
   destruct(SourceParallelReadIdlePath.complete T mode fuel pins ds hash parts base gate jobs stride programs joined owner lastLow lastHigh middle answer
    Initialized MiddleStop MiddleAt MiddleFree MiddleOwner)as[after[stopped[count[Idle Rest]]]].
   exists after,(first++IT.events stopped count),(IT.endpoint lastLow lastHigh count);eapply idle;[exact First|exact Idle].
Qed.
End Program.
End SourceParallelReadNextReadyCycle.
Print Assumptions SourceParallelReadNextReadyCycle.actual.
Print Assumptions SourceParallelReadNextReadyCycle.control.
Print Assumptions SourceParallelReadNextReadyCycle.complete.
