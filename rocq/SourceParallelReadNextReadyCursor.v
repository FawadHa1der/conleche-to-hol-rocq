(** The original stop/pop-to-cursor relation is constructively executable
    after an extended-runtime history, including an earlier locked read.
    Its source trace is derived without requiring an older-runtime prefix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeNextReadyPrelude SourceParallelRuntimeNextReadyCursor
 SourceParallelRuntimeReadMachine SourceParallelReadPreludeFramed SourceParallelReadCursorBranch
 SourceParallelRuntimePreludeFramed SourceParallelRuntimeCursorBranch SourceParallelRuntimeSchedulerFrame
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyCursor.
Module N:=SourceSchedulerNextReadyControl.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Executed:=SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs.
Theorem control stride programs prefix owner low high before after events choice:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Stop)events choice.
Proof.
 intros Prefix Run;destruct Run as[after events answer Prelude|middle after first last choice Prelude Cursor].
 - exact(SourceParallelRuntimeNextReadyPrelude.control T ds hash base gate jobs owner low high before after events _ Prelude).
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   assert(MiddleValid:SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs middle).
   { eapply(SourceParallelRuntimeReadMachine.history T mode fuel pins ds hash parts base gate jobs before visits middle);[apply SourceParallelRuntimeReadMachine.included;exact Actual|
      exact(SourceParallelRuntimeReadMachine.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)]. }
   eapply SourceSchedulerNextReadyTrace.append.
   + exact(SourceParallelRuntimeNextReadyPrelude.control T ds hash base gate jobs owner low high before middle first _ Prelude).
   + exact(SourceParallelReadCursorBranch.control T ds hash base gate jobs owner low high middle after last choice MiddleValid Cursor).
Qed.
Theorem complete stride programs prefix owner low high before previous:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))=None->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T before)owner=(low,high)->
 exists after events choice,Executed owner low high before after events choice.
Proof.
 intros Prefix Stop At Free Unowned Count Cursor Block.
 destruct(SourceParallelReadPreludeFramed.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix
 owner low high before previous Prefix Stop At Free Unowned)as[middle[first[choice[Prelude Frame]]]].
 assert(Cases:choice=N.mkState low high N.Cursor \/ exists answer,choice=N.mkState low high(N.Returned answer)).
 { destruct Prelude as[read[stopped[Read Rest]]];destruct stopped.
   - right;exists None;exact(proj2(proj2 Rest)).
   - destruct Rest as[answer[Pop[Events Choice]]];destruct answer as[key|].
     + right;exists(Some key);exact Choice.
     + left;exact Choice. }
 destruct Cases as[Choice|[answer Choice]];subst choice.
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   assert(MiddleValid:SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs middle).
   { eapply(SourceParallelRuntimeReadMachine.history T mode fuel pins ds hash parts base gate jobs before visits middle);[apply SourceParallelRuntimeReadMachine.included;exact Actual|
      exact(SourceParallelRuntimeReadMachine.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)]. }
   assert(CountAfter:SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
    (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T middle))).
   { exact(SourceParallelRuntimeSchedulerFrame.ready T owner before middle Frame Count). }
   assert(CursorAfter:SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
    (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T middle)))).
   { rewrite(SourceParallelRuntimeSchedulerFrame.reference T before middle Frame);exact Cursor. }
   assert(BlockAfter:SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T middle)owner=(low,high)).
   { unfold SourceParallelRuntimeCursorBranch.cursor;rewrite(SourceParallelRuntimeSchedulerFrame.cursor T before middle Frame);exact Block. }
   destruct(SourceParallelReadCursorBranch.complete T mode fuel pins ds hash parts base gate jobs owner low high middle
    MiddleValid CountAfter CursorAfter BlockAfter)as[after[last[out Selected]]].
   exists after,(first++last),out;eapply SourceParallelRuntimeNextReadyCursor.selected;[exact Prelude|exact Selected].
 - exists middle,first,(N.mkState low high(N.Returned answer));apply SourceParallelRuntimeNextReadyCursor.finished;exact Prelude.
Qed.
End Program.
End Result.
End SourceParallelReadNextReadyCursor.
Print Assumptions SourceParallelReadNextReadyCursor.control.
Print Assumptions SourceParallelReadNextReadyCursor.complete.
