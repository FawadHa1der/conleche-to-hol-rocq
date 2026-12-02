(** The source stop/pop prelude and cursor/count branch execute together.
    A real stop or successful deferred pop returns immediately. Only an
    empty pop reaches the actual old/fresh cursor selection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeNextReadyPrelude
 SourceParallelRuntimePreludeFramed SourceParallelRuntimeCursorBranch SourceParallelRuntimeSchedulerFrame
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeNextReadyCursor.
Module N:=SourceSchedulerNextReadyControl.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Executed owner low high before:
 SourceParallelCallerMachine.State T->list N.Event->N.State->Prop:=
 |finished:forall after events answer,
  SourceParallelRuntimeNextReadyPrelude.Executed T ds hash base gate jobs owner low high before after events
   (N.mkState low high(N.Returned answer))->
  Executed owner low high before after events(N.mkState low high(N.Returned answer))
 |selected:forall middle after first last choice,
  SourceParallelRuntimeNextReadyPrelude.Executed T ds hash base gate jobs owner low high before middle first
   (N.mkState low high N.Cursor)->
  SourceParallelRuntimeCursorBranch.Executed T ds owner low high middle after last choice->
  Executed owner low high before after(first++last)choice.
Theorem actual owner low high before after events choice:Executed owner low high before after events choice->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run as[after events answer Prelude|middle after first last choice Prelude Cursor].
 - exact(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before after events _ Prelude).
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[left Left].
   destruct(SourceParallelRuntimeCursorBranch.actual T mode fuel pins ds hash parts base gate jobs owner low high middle after last choice Cursor)as[right Right].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Left _ _ Right)as(visits & Joined & _).
   exists visits;exact Joined.
Qed.
Theorem control stride programs prefix owner low high before after events choice:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Stop)events choice.
Proof.
 intros Prefix Run;destruct Run as[after events answer Prelude|middle after first last choice Prelude Cursor].
 - exact(SourceParallelRuntimeNextReadyPrelude.control T ds hash base gate jobs owner low high before after events _ Prelude).
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as(joined & Initialized & _).
   eapply SourceSchedulerNextReadyTrace.append.
   + exact(SourceParallelRuntimeNextReadyPrelude.control T ds hash base gate jobs owner low high before middle first _ Prelude).
   + exact(SourceParallelRuntimeCursorBranch.control T mode fuel pins ds hash parts base gate jobs stride programs joined owner low high middle after last choice Initialized Cursor).
Qed.
Theorem complete stride programs prefix owner low high before previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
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
 destruct(SourceParallelRuntimePreludeFramed.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix
 owner low high before previous Prefix Stop At Free Unowned)as[middle[first[choice[Prelude Frame]]]].
 assert(Cases:choice=N.mkState low high N.Cursor \/ exists answer,choice=N.mkState low high(N.Returned answer)).
 { destruct Prelude as[read[stopped[Read Rest]]];destruct stopped.
   - right;exists None;exact(proj2(proj2 Rest)).
   - destruct Rest as[answer[Pop[Events Choice]]];destruct answer as[key|].
     + right;exists(Some key);exact Choice.
     + left;exact Choice. }
 destruct Cases as[Choice|[answer Choice]];subst choice.
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as(joined & Initialized & _).
   assert(CountAfter:SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
    (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T middle))).
   { exact(SourceParallelRuntimeSchedulerFrame.ready T owner before middle Frame Count). }
   assert(CursorAfter:SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
    (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T middle)))).
   { rewrite(SourceParallelRuntimeSchedulerFrame.reference T before middle Frame);exact Cursor. }
   assert(BlockAfter:SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T middle)owner=(low,high)).
   { unfold SourceParallelRuntimeCursorBranch.cursor;rewrite(SourceParallelRuntimeSchedulerFrame.cursor T before middle Frame);exact Block. }
   destruct(SourceParallelRuntimeCursorBranch.complete T mode fuel pins ds hash parts base gate jobs stride programs joined owner low high middle
    Initialized CountAfter CursorAfter BlockAfter)as[after[last[out Selected]]].
   exists after,(first++last),out;eapply selected;[exact Prelude|exact Selected].
 - exists middle,first,(N.mkState low high(N.Returned answer));apply finished;exact Prelude.
Qed.
End Program.
End Result.
End SourceParallelRuntimeNextReadyCursor.
Print Assumptions SourceParallelRuntimeNextReadyCursor.control.
Print Assumptions SourceParallelRuntimeNextReadyCursor.complete.
