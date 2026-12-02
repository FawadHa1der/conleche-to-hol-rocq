(** Selected-command strengthening for nextReady: preserve the actual
    caller and primitive ticks through popDeferred, without a generic routing step. *)
(** Complete actual pop critical section with dependency/cursor framing. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorEntryProgress SourceSchedulerQueueActorTreeCalls
 SourceSchedulerQueueActorTreeTicks SourceSchedulerReleaseQueueWrite SourceSchedulerQueueActorTailProgress
 SourceSchedulerQueueCriticalComplete SourceSchedulerCountModifyCaller SourceSchedulerTreeModifyCaller SourceSchedulerTreeFramedComplete
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceDeferredTreeModifyOnly SourceDeferredRawFrames
 SourceDeferredCriticalAdvance SourceDeferredStageCallbacks SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceSchedulerMutexFinite SourceDeferredCallerProgram SourceDeferredRefCalls.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames SourceSchedulerQueueSelectedPopEntry SourceSchedulerQueueSelectedPopTree SourceSchedulerReleaseQueueUnlock.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerQueueSelectedPopCritical.
Section Payload.
Context(V:Type)(who:nat).
Theorem popped hash base gate ds jobs s:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceSchedulerQueueCriticalComplete.pop->SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some who->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))) /\ SourceSchedulerQueueActorPopFrames.Frame V s out /\ SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V out))=None.
Proof.
 intros Valid Quiet Only At Idle Own.
 destruct(SourceSchedulerQueueSelectedPopEntry.pop V who hash base gate ds jobs s SourceSchedulerQueueCriticalComplete.pop_next Valid Quiet At Idle Own)
 as[beg[Enter[Begin[BeginQuiet[BeginAt[ActiveB[PhaseB[Selected Frame1]]]]]]]].
 pose proof(SourceSchedulerReleaseQueueTrace.only V who hash base gate ds jobs s beg Enter Valid Quiet Only)as BeginOnly.
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V beg)=Some(who,SourceDeferredRefCalls.popTree)).
 { unfold SourceDeferredStageCallbacks.tree_permit;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerQueueSelectedPopTree.remove V who hash base gate ds jobs beg SourceSchedulerQueueCriticalComplete.pop_next Begin BeginQuiet BeginOnly BeginAt TreePermit)
 as[tree[TreeRun[TreeValid[TreeQuiet[TreeAt[TreeAdvance Frame2]]]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.removed who _ _ TreeAdvance PhaseB)as PhaseT.
 change(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V tree))=match SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V beg)with None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end)in PhaseT.
 rewrite Selected in TreeAt,PhaseT.
 destruct(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))as[key|]eqn:Pick.
 - assert(CountPermit:SourceDeferredStageCallbacks.count_permit(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(who,SourceSchedulerCountModifyCaller.callback SourceSchedulerCountModifyCaller.Subtract)).
   { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT,PhaseT;reflexivity. }
   destruct(SourceSchedulerReleaseQueueWrite.complete V who hash base gate ds jobs tree SourceSchedulerCountModifyCaller.Subtract(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return(Some key)))TreeValid TreeQuiet TreeAt CountPermit)
   as[count[CountRun[CountValid[CountQuiet[CountAt[CountOthers[CountStable CountAdvance]]]]]]].
   assert(Frame3:SourceSchedulerQueueActorPopFrames.Frame V tree count)by(apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 CountStable))).
   change(SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(SourceSchedulerQueueActorTreeTicks.stage V count))in CountAdvance.
   assert(ActiveC:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V count)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
   pose proof(SourceDeferredCriticalAdvance.subtracted who _ _ key CountAdvance PhaseT)as PhaseC.
   destruct(SourceSchedulerReleaseQueueUnlock.unlock V who hash base gate ds jobs count(Some key)(SourceDeferredCallerProgram.Return(Some key))CountValid CountQuiet CountAt ActiveC PhaseC)
   as[out[UnlockRun[After[Ready[OutAt[OutIdle[Frame4 Unowned]]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseQueueTrace.append;[exact Enter|eapply SourceSchedulerReleaseQueueTrace.append;[exact TreeRun|eapply SourceSchedulerReleaseQueueTrace.append;[exact CountRun|exact UnlockRun]]]|split;[exact After|split;[exact Ready|split;[exact OutAt|]]]].
   split;[|exact Unowned].
   eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame1|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame2|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame3|exact Frame4]]].
 - destruct(SourceSchedulerReleaseQueueUnlock.unlock V who hash base gate ds jobs tree None(SourceDeferredCallerProgram.Return None)TreeValid TreeQuiet TreeAt ActiveT PhaseT)
   as[out[UnlockRun[After[Ready[OutAt[OutIdle[Frame4 Unowned]]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseQueueTrace.append;[exact Enter|eapply SourceSchedulerReleaseQueueTrace.append;[exact TreeRun|exact UnlockRun]]|split;[exact After|split;[exact Ready|split;[exact OutAt|]]]].
   split;[|exact Unowned].
   eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame1|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame2|exact Frame4]].
Qed.
End Payload.
End SourceSchedulerQueueSelectedPopCritical.
Print Assumptions SourceSchedulerQueueSelectedPopCritical.popped.
