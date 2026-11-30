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
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCriticalComplete.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueued hash base gate ds jobs s kept records answer notices:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerQueueCriticalComplete.enqueue records answer notices)->SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))->
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer).
Proof.
 intros Valid Quiet Only At Finite Idle Own Layout.
 set(tail:=SourceDeferredCallerProgram.notify notices(SourceDeferredCallerProgram.Return answer)).
 set(afterTree:=SourceDeferredCallerProgram.AddCount(length records)(SourceDeferredCallerProgram.Unlock tail)).
 destruct(SourceSchedulerQueueActorEntryProgress.enqueue V who hash base gate ds jobs s kept records afterTree Valid Quiet At Idle Own Layout)
 as[beg[Enter[Begin[BeginQuiet[BeginAt[ActiveB PhaseB]]]]]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s beg Enter Valid Quiet Only)as BeginOnly.
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V beg)=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)).
 { unfold SourceDeferredStageCallbacks.tree_permit;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerQueueActorTreeCalls.insert V who hash base gate ds jobs beg records afterTree Begin BeginQuiet BeginOnly BeginAt TreePermit)
 as[tree[TreeRun[TreeValid[TreeQuiet[TreeAt TreeAdvance]]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.inserted who _ _ records TreeAdvance PhaseB)as PhaseT.
 assert(CountPermit:SourceDeferredStageCallbacks.count_permit(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(who,SourceSchedulerCountModifyCaller.callback(SourceSchedulerCountModifyCaller.Add(length records)))).
 { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT,PhaseT;reflexivity. }
 destruct(SourceSchedulerQueueActorWriteProgress.complete V who hash base gate ds jobs tree(SourceSchedulerCountModifyCaller.Add(length records))(SourceDeferredCallerProgram.Unlock tail)TreeValid TreeQuiet TreeAt CountPermit)
 as[count[CountRun[CountValid[CountQuiet[CountAt[CountOthers[CountStable CountAdvance]]]]]]].
 change(SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(SourceSchedulerQueueActorTreeTicks.stage V count))in CountAdvance.
 assert(ActiveC:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V count)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
 pose proof(SourceDeferredCriticalAdvance.added who _ _(length records)CountAdvance PhaseT)as PhaseC.
 destruct(SourceSchedulerQueueActorTailProgress.unlock V who hash base gate ds jobs count None tail CountValid CountQuiet CountAt ActiveC PhaseC)
 as[unlocked[UnlockRun[UnlockedValid[UnlockedQuiet[UnlockedAt UnlockedIdle]]]]].
 assert(Prefix:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s unlocked).
 { eapply SourceSchedulerQueueActorPaths.append;[exact Enter|eapply SourceSchedulerQueueActorPaths.append;[exact TreeRun|eapply SourceSchedulerQueueActorPaths.append;[exact CountRun|exact UnlockRun]]]. }
 pose proof(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s unlocked Prefix Valid Quiet Finite)as UnlockedFinite.
 destruct(SourceSchedulerQueueActorTailProgress.notifications V who hash base gate ds jobs notices(SourceDeferredCallerProgram.Return answer)unlocked UnlockedValid UnlockedQuiet UnlockedAt UnlockedFinite)
 as[out[NotifyRun[After[Ready[OutAt OutFinite]]]]].
 exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact Prefix|exact NotifyRun]|split;[exact After|split;[exact Ready|exact OutAt]]].
Qed.
Theorem popped hash base gate ds jobs s:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceSchedulerQueueCriticalComplete.pop->SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some who->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))).
Proof.
 intros Valid Quiet Only At Idle Own.
 destruct(SourceSchedulerQueueActorEntryProgress.pop V who hash base gate ds jobs s SourceSchedulerQueueCriticalComplete.pop_next Valid Quiet At Idle Own)
 as[beg[Enter[Begin[BeginQuiet[BeginAt[ActiveB[PhaseB Selected]]]]]]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s beg Enter Valid Quiet Only)as BeginOnly.
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V beg)=Some(who,SourceDeferredRefCalls.popTree)).
 { unfold SourceDeferredStageCallbacks.tree_permit;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerQueueActorTreeCalls.remove V who hash base gate ds jobs beg SourceSchedulerQueueCriticalComplete.pop_next Begin BeginQuiet BeginOnly BeginAt TreePermit)
 as[tree[TreeRun[TreeValid[TreeQuiet[TreeAt TreeAdvance]]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.removed who _ _ TreeAdvance PhaseB)as PhaseT.
 change(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V tree))=match SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V beg)with None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end)in PhaseT.
 rewrite Selected in TreeAt,PhaseT.
 destruct(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))as[key|]eqn:Pick.
 - assert(CountPermit:SourceDeferredStageCallbacks.count_permit(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(who,SourceSchedulerCountModifyCaller.callback SourceSchedulerCountModifyCaller.Subtract)).
   { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT,PhaseT;reflexivity. }
   destruct(SourceSchedulerQueueActorWriteProgress.complete V who hash base gate ds jobs tree SourceSchedulerCountModifyCaller.Subtract(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return(Some key)))TreeValid TreeQuiet TreeAt CountPermit)
   as[count[CountRun[CountValid[CountQuiet[CountAt[CountOthers[CountStable CountAdvance]]]]]]].
   change(SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V tree)=Some(SourceSchedulerQueueActorTreeTicks.stage V count))in CountAdvance.
   assert(ActiveC:SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V count)=Some who)by(rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
   pose proof(SourceDeferredCriticalAdvance.subtracted who _ _ key CountAdvance PhaseT)as PhaseC.
   destruct(SourceSchedulerQueueActorTailProgress.unlock V who hash base gate ds jobs count(Some key)(SourceDeferredCallerProgram.Return(Some key))CountValid CountQuiet CountAt ActiveC PhaseC)
   as[out[UnlockRun[After[Ready[OutAt OutIdle]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact Enter|eapply SourceSchedulerQueueActorPaths.append;[exact TreeRun|eapply SourceSchedulerQueueActorPaths.append;[exact CountRun|exact UnlockRun]]]|split;[exact After|split;[exact Ready|exact OutAt]]].
 - destruct(SourceSchedulerQueueActorTailProgress.unlock V who hash base gate ds jobs tree None(SourceDeferredCallerProgram.Return None)TreeValid TreeQuiet TreeAt ActiveT PhaseT)
   as[out[UnlockRun[After[Ready[OutAt OutIdle]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact Enter|eapply SourceSchedulerQueueActorPaths.append;[exact TreeRun|exact UnlockRun]]|split;[exact After|split;[exact Ready|exact OutAt]]].
Qed.
End Payload.
End SourceSchedulerQueueActorCriticalComplete.
Print Assumptions SourceSchedulerQueueActorCriticalComplete.enqueued.
Print Assumptions SourceSchedulerQueueActorCriticalComplete.popped.
