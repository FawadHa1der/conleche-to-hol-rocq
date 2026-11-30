(** Complete literal queue critical sections inside simultaneous actor
    execution. Entry derives tree permission; each physical release derives
    the next count/finish phase, followed by actual unlock/notifications. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorEntryProgress SourceSchedulerQueueActorTreeCalls
 SourceSchedulerQueueActorTreeTicks SourceSchedulerQueueActorWriteProgress SourceSchedulerQueueActorTailProgress
 SourceSchedulerQueueCriticalComplete SourceSchedulerCountModifyCaller SourceSchedulerTreeModifyCaller SourceSchedulerTreeFramedComplete
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceDeferredTreeModifyOnly SourceDeferredRawFrames
 SourceDeferredCriticalAdvance SourceDeferredStageCallbacks SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceSchedulerMutexFinite SourceDeferredCallerProgram SourceDeferredRefCalls.
From ConLeche Require Import SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorEnqueueEntryFrame SourceSchedulerQueueActorEnqueueTreeFrame SourceSchedulerQueueActorUnlockFrame SourceSchedulerQueueActorNotifyFrame SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorEnqueueCriticalFrame.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueued hash base gate ds jobs s kept records answer notices:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerQueueCriticalComplete.enqueue records answer notices)->SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))->
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\ SourceSchedulerQueueActorEnqueueFrames.Frame V who kept s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=None.
Proof.
 intros Valid Quiet Only At Finite Idle Own Layout.
 set(tail:=SourceDeferredCallerProgram.notify notices(SourceDeferredCallerProgram.Return answer)).
 set(afterTree:=SourceDeferredCallerProgram.AddCount(length records)(SourceDeferredCallerProgram.Unlock tail)).
 destruct(SourceSchedulerQueueActorEnqueueEntryFrame.enqueue V who hash base gate ds jobs s kept records afterTree Valid Quiet At Idle Own Layout)
 as[beg[Enter[Begin[BeginQuiet[BeginAt[ActiveB[PhaseB Frame1]]]]]]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s beg Enter Valid Quiet Only)as BeginOnly.
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V beg)=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)).
 { unfold SourceDeferredStageCallbacks.tree_permit;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerQueueActorEnqueueTreeFrame.insert V who hash base gate ds jobs beg records afterTree Begin BeginQuiet BeginOnly BeginAt TreePermit)
 as[tree[TreeRun[TreeValid[TreeQuiet[TreeAt[TreeAdvance Frame2]]]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.inserted who _ _ records TreeAdvance PhaseB)as PhaseT.
 assert(CountPermit:SourceDeferredStageCallbacks.count_permit(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(who,SourceSchedulerCountModifyCaller.callback(SourceSchedulerCountModifyCaller.Add(length records)))).
 { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT,PhaseT;reflexivity. }
 destruct(SourceSchedulerQueueActorWriteProgress.complete V who hash base gate ds jobs tree(SourceSchedulerCountModifyCaller.Add(length records))(SourceDeferredCallerProgram.Unlock tail)TreeValid TreeQuiet TreeAt CountPermit)
 as[count[CountRun[CountValid[CountQuiet[CountAt[CountOthers[CountStable CountAdvance]]]]]]].
 assert(Frame3:SourceSchedulerQueueActorPopFrames.Frame V tree count)by(apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 CountStable))).
 change(SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(SourceSchedulerQueueActorTreeTicks.stage V count))in CountAdvance.
 assert(ActiveC:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V count)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
 pose proof(SourceDeferredCriticalAdvance.added who _ _(length records)CountAdvance PhaseT)as PhaseC.
 destruct(SourceSchedulerQueueActorUnlockFrame.unlock V who hash base gate ds jobs count None tail CountValid CountQuiet CountAt ActiveC PhaseC)
 as[unlocked[UnlockRun[UnlockedValid[UnlockedQuiet[UnlockedAt[UnlockedIdle[Frame4 Owner]]]]]]].
 assert(Prefix:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s unlocked).
 { eapply SourceSchedulerQueueActorPaths.append;[exact Enter|eapply SourceSchedulerQueueActorPaths.append;[exact TreeRun|eapply SourceSchedulerQueueActorPaths.append;[exact CountRun|exact UnlockRun]]]. }
 pose proof(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s unlocked Prefix Valid Quiet Finite)as UnlockedFinite.
 destruct(SourceSchedulerQueueActorNotifyFrame.notifications V who hash base gate ds jobs notices(SourceDeferredCallerProgram.Return answer)unlocked UnlockedValid UnlockedQuiet UnlockedAt UnlockedFinite)
 as[out[NotifyRun[After[Ready[OutAt[OutFinite[Frame5 Owner5]]]]]]].
 exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact Prefix|exact NotifyRun]|split;[exact After|split;[exact Ready|split;[exact OutAt|]]]].
 split;[|rewrite Owner5;exact Owner].
 eapply SourceSchedulerQueueActorEnqueueFrames.after;[exact Frame1|].
 eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame2|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame3|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame4|exact Frame5]]].
Qed.
End Payload.
End SourceSchedulerQueueActorEnqueueCriticalFrame.
Print Assumptions SourceSchedulerQueueActorEnqueueCriticalFrame.enqueued.
