(** Stop/pop and cursor selection construct the concrete endpoint
    conditions for the following idle branch. Each fact is transported by
    the actual call frames, rather than supplied for the resulting state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadPreludeReady SourceParallelReadCursorBranch
 SourceParallelReadCursorQueueFrame SourceParallelReadCursorAvailability SourceParallelReadCalls SourceParallelRuntimeReadMachine
 SourceParallelRuntimeNextReadyCursor SourceParallelRuntimeNextReadyPrelude SourceParallelRuntimeCursorBranch
 SourceParallelRuntimeSchedulerFrame SourceParallelCallerMachine SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor
 SourceSchedulerMutex SourceDeferredCallerLockGrammar SourceDeferredCallerProgram SourceTypedRefGetCall
 SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyReady.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module N:=SourceSchedulerNextReadyControl.
Module F:=SourceParallelReadCursorQueueFrame.
Module AS:=SourceSchedulerQueueActorState.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete stride programs prefix owner low high before previous:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(C.stop T before)->
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=AS.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T before))->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T before)owner=(low,high)->
 exists after events choice answer,
 SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events choice /\
 SourceTypedRefGetCall.Available bool unit owner(C.stop T after) /\
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T after)owner=AS.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T after) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T after))=None /\
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T after)owner=(N.lo choice,N.hi choice) /\
 SourceParallelReadCursorAvailability.Ready T owner after.
Proof.
 intros Prefix Stop At Free Unowned Count Cursor Block.
 destruct(SourceParallelReadPreludeReady.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix
  owner low high before previous Prefix Stop At Free Unowned)
  as[middle[first[choice[answer[Prelude[Frame[MiddleStop[MiddleAt[MiddleFree MiddleOwner]]]]]]]]].
 assert(MiddleCount:SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T middle)).
 { exact(SourceParallelRuntimeSchedulerFrame.ready T owner before middle Frame Count). }
 assert(MiddleCursor:SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T middle))).
 { unfold Q.scheduler;rewrite(SourceParallelRuntimeSchedulerFrame.reference T before middle Frame);exact Cursor. }
 assert(MiddleBlock:SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T middle)owner=(low,high)).
 { unfold SourceParallelRuntimeCursorBranch.cursor;rewrite(SourceParallelRuntimeSchedulerFrame.cursor T before middle Frame);exact Block. }
 assert(Cases:choice=N.mkState low high N.Cursor \/ exists result,choice=N.mkState low high(N.Returned result)).
 { destruct Prelude as[read[stopped[Read Rest]]];destruct stopped.
   - right;exists None;exact(proj2(proj2 Rest)).
   - destruct Rest as[result[Pop[Events Choice]]];destruct result as[key|].
     + right;exists(Some key);exact Choice.
     + left;exact Choice. }
 destruct Cases as[Choice|[result Choice]];subst choice.
 - destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   assert(MiddleValid:R.Valid T ds hash base gate jobs middle).
   { eapply(R.history T mode fuel pins ds hash parts base gate jobs before visits middle);[apply R.included;exact Actual|
      exact(R.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)]. }
   destruct(SourceParallelReadCursorBranch.complete T mode fuel pins ds hash parts base gate jobs owner low high middle
    MiddleValid MiddleCount MiddleCursor MiddleBlock)as[after[last[out Selected]]].
   pose proof(F.branch T ds owner low high middle after last out Selected)as QueueFrame.
   destruct QueueFrame as[Locals[Raw StopFrame]].
   assert(Framed:F.Frame T middle after)by(split;[exact Locals|split;assumption]).
   exists after,(first++last),out,answer;split.
   + eapply SourceParallelRuntimeNextReadyCursor.selected;[exact Prelude|exact Selected].
   + split;[rewrite StopFrame;exact MiddleStop|split;[rewrite Locals;exact MiddleAt|split]].
     * unfold SourceSchedulerQueueActorAmbientCalls.Free.
       change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free
        (SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T after))).
       rewrite(F.phase T owner middle after Framed);exact MiddleFree.
     * split;[exact(F.unowned T middle after Framed MiddleOwner)|].
       split;[exact(SourceParallelReadCursorBranch.block T ds hash base gate jobs owner low high middle after last out MiddleValid Selected)|].
       eapply(SourceParallelReadCursorAvailability.branch T mode fuel pins ds hash parts base gate jobs owner low high middle after last out);[exact MiddleValid|exact Selected|split;[exact MiddleCount|exact MiddleCursor]].
 - exists middle,first,(N.mkState low high(N.Returned result)),answer;split.
   + apply SourceParallelRuntimeNextReadyCursor.finished;exact Prelude.
   + split;[exact MiddleStop|split;[exact MiddleAt|split;[exact MiddleFree|split;[exact MiddleOwner|split;[exact MiddleBlock|split;[exact MiddleCount|exact MiddleCursor]]]]]].
Qed.
End Program.
End SourceParallelReadNextReadyReady.
Print Assumptions SourceParallelReadNextReadyReady.complete.
