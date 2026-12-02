(** A literal nextReady iteration that returns to its stop test restores
    every entry condition for another iteration. Sleeping remains a
    distinct suspended outcome and does not imply a notification. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadNextReadyReady SourceParallelReadNextReadyCycle
 SourceParallelReadIdleReady SourceParallelReadIdleGlobalFrame SourceParallelReadCursorAvailability
 SourceParallelReadCalls SourceParallelRuntimeReadMachine SourceParallelRuntimeNextReadyCursor
 SourceParallelRuntimeCursorBranch SourceParallelCallerMachine SourceSchedulerNextReadyControl
 SourceSchedulerNextReadyIdleTrace SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorIdlePathFramed SourceSchedulerControlledIdleExit
 SourceSchedulerLocalCursor SourceSchedulerMutex SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceTypedRefGetCall SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyReturn.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module N:=SourceSchedulerNextReadyControl.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Module A:=SourceParallelReadCursorAvailability.
Module F:=SourceParallelReadIdleGlobalFrame.
Module Cycle:=SourceParallelReadNextReadyCycle.
Module AS:=SourceSchedulerQueueActorState.
Section Program.
Context(T:Type).
Definition Ready owner low high s:=SourceTypedRefGetCall.Available bool unit owner(C.stop T s) /\
 exists previous,AS.actors SourceParallelInstallBody.Packet(Q.scheduler T s)owner=AS.Ready(SourceDeferredCallerProgram.Return previous) /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T s) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T s))=None /\
 A.Ready T owner s /\ SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T s)owner=(low,high).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete stride programs prefix owner low high before:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 Ready owner low high before->exists after events next,
 Cycle.Executed T ds hash base gate jobs owner low high before after events next /\
 (N.phase next=N.Stop->Ready owner(N.lo next)(N.hi next)after).
Proof.
 intros Prefix[Stop[previous[At[Free[Unowned[[Count Cursor]Block]]]]]].
 destruct(SourceParallelReadNextReadyReady.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before previous
  Prefix Stop At Free Unowned Count Cursor Block)
  as[middle[first[next[answer[First[MiddleStop[MiddleAt[MiddleFree[MiddleOwner[MiddleBlock MiddleReady]]]]]]]]]].
 destruct(Cycle.cursor_cases T ds hash base gate jobs owner low high before middle first next First)as[[result Returned]|[Again|Request]].
 - exists middle,first,next;split;[eapply Cycle.returned;[exact First|exact Returned]|].
   intro Impossible;rewrite Returned in Impossible;discriminate.
 - exists middle,first,next;split;[eapply Cycle.retry;[exact First|exact Again]|].
   intro StopAgain;split;[exact MiddleStop|exists answer;split;[exact MiddleAt|split;[exact MiddleFree|split;[exact MiddleOwner|split;assumption]]]].
 - destruct next as[lastLow lastHigh phase];cbn[N.phase]in Request;subst phase.
   destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ First)as[visits Runtime].
   destruct(Q.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _
    (R.included T mode fuel pins ds hash parts base gate jobs _ _ _ Runtime))as[joined Initialized].
   destruct(SourceParallelReadIdleReady.complete T mode fuel pins ds hash parts base gate jobs stride programs joined owner lastLow lastHigh middle answer
    Initialized MiddleStop MiddleAt MiddleFree MiddleOwner)
    as[after[stopped[count[Idle[Phase[AfterStop[[returned AfterAt]AfterOwner]]]]]]].
   exists after,(first++IT.events stopped count),(IT.endpoint lastLow lastHigh count);split.
   + eapply Cycle.idle;[exact First|exact Idle].
   + intro NextStop.
     assert(Sleep:SourceSchedulerQueueActorIdlePathFramed.sleeping count=false).
     { unfold IT.endpoint in NextStop;cbn[N.phase]in NextStop;destruct(SourceSchedulerQueueActorIdlePathFramed.sleeping count);[discriminate|reflexivity]. }
     split;[exact AfterStop|exists returned;split;[exact AfterAt|split]].
     * unfold SourceSchedulerQueueActorAmbientCalls.Free.
       change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free
        (SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T after))).
       rewrite Phase,Sleep;right;reflexivity.
     * split;[exact AfterOwner|split].
       -- exact(F.idle_ready T ds hash base gate jobs owner owner _ _ _ _ _ Idle MiddleReady).
       -- rewrite(F.idle_block T ds hash base gate jobs owner _ _ _ _ _ Idle owner);exact MiddleBlock.
Qed.
End Program.
End SourceParallelReadNextReadyReturn.
Print Assumptions SourceParallelReadNextReadyReturn.complete.
