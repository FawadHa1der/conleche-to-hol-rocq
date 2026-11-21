(** Complete literal queue critical sections after acquisition. Setup,
    tree/count invocations, physical releases, source resumption, unlock
    and notifications are constructed in order. No intermediate callback
    permission, completed reply or notification choice is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerFramedEntry SourceSchedulerTreeFramedComplete SourceSchedulerTreeModifyCaller
 SourceSchedulerCountStageProgress SourceSchedulerCountModifyCaller SourceSchedulerCountFramedProgress
 SourceSchedulerTailFramedProgress SourceSchedulerMutexFinite SourceSchedulerActorQuiet SourceDeferredCriticalAdvance
 SourceDeferredRawFrames SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceDeferredStageCallbacks
 SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly SourceDeferredRefCalls SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueCriticalComplete.
Definition enqueue records answer notices:=SourceDeferredCallerProgram.Insert records
 (SourceDeferredCallerProgram.AddCount(length records)(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.notify notices(SourceDeferredCallerProgram.Return answer)))).
Definition pop_next answer:=match answer with
 |None=>SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return None)
 |Some key=>SourceDeferredCallerProgram.SubtractCount(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return(Some key)))end.
Definition pop:=SourceDeferredCallerProgram.Remove pop_next.
Section Payload.
Context(V:Type)(who:nat).
Definition control(s:SourceSchedulerRawDeferredState.State V):=SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s).
Theorem enqueued hash base gate ds jobs s kept records answer notices:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(enqueue records answer notices))->
 SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(control s))->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(control s))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(enqueue records answer notices))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)).
Proof.
 intros Valid Only Quiet Finite Idle Own Layout.
 set(tail:=SourceDeferredCallerProgram.notify notices(SourceDeferredCallerProgram.Return answer)).
 set(afterTree:=SourceDeferredCallerProgram.AddCount(length records)(SourceDeferredCallerProgram.Unlock tail)).
 destruct(SourceSchedulerFramedEntry.enqueue V who hash base gate ds jobs s kept records afterTree Valid Only Quiet Idle Own Layout)
 as[beg[Begin[BeginOnly[BeginQuiet[ActiveB[PhaseB Enter]]]]]].
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(control beg)=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)).
 { unfold SourceDeferredStageCallbacks.tree_permit,control;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerTreeFramedComplete.insert V who hash base gate ds jobs beg records afterTree Begin BeginOnly TreePermit BeginQuiet)
 as[tree[TreeValid[TreeQuiet[TreeAdvance TreeRun]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(control tree)=Some who)by(unfold control;rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.inserted who _ _ records TreeAdvance PhaseB)as PhaseT.
 assert(CountPermit:SourceDeferredStageCallbacks.count_permit(control tree)=Some(who,SourceSchedulerCountModifyCaller.callback(SourceSchedulerCountModifyCaller.Add(length records)))).
 { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT;unfold control in *;rewrite PhaseT;reflexivity. }
 destruct(SourceSchedulerCountStageProgress.complete V who hash base gate ds jobs tree(SourceSchedulerCountModifyCaller.Add(length records))(SourceDeferredCallerProgram.Unlock tail)TreeValid TreeQuiet CountPermit)
 as[count[CountValid[CountQuiet[CountAdvance CountRun]]]].
 assert(ActiveC:SourceSchedulerDeferredLock.active(control count)=Some who)by(unfold control;rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
 pose proof(SourceDeferredCriticalAdvance.added who _ _(length records)CountAdvance PhaseT)as PhaseC.
 destruct(SourceSchedulerTailFramedProgress.unlock V who hash base gate ds jobs count None tail CountValid CountQuiet ActiveC PhaseC)
 as[unlocked[UnlockedValid[UnlockedQuiet[UnlockedIdle UnlockRun]]]].
 assert(Prefix:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(enqueue records answer notices))(SourceSchedulerDeferredCallerState.Ready V unlocked tail)).
 { eapply SourceSchedulerCountFramedProgress.append;[exact Enter|].
   eapply SourceSchedulerCountFramedProgress.append;[exact TreeRun|].
   eapply SourceSchedulerCountFramedProgress.append;[exact CountRun|exact UnlockRun]. }
 pose proof(SourceSchedulerTailFramedProgress.finite_history V who hash base gate ds jobs _ _ _ _ Prefix Valid Finite)as UnlockedFinite.
 destruct(SourceSchedulerTailFramedProgress.notifications V who hash base gate ds jobs notices(SourceDeferredCallerProgram.Return answer)unlocked UnlockedValid UnlockedQuiet UnlockedFinite)
 as[out[After[Ready[OutFinite NotifyRun]]]].
 exists out;split;[exact After|split;[exact Ready|eapply SourceSchedulerCountFramedProgress.append;[exact Prefix|exact NotifyRun]]].
Qed.
Theorem popped hash base gate ds jobs s:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s pop)->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(control s))=Some who->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(SourceSchedulerTreeFramedComplete.selected V s))) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s pop)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(SourceSchedulerTreeFramedComplete.selected V s))).
Proof.
 intros Valid Only Quiet Idle Own.
 destruct(SourceSchedulerFramedEntry.pop V who hash base gate ds jobs s pop_next Valid Only Quiet Idle Own)
 as[beg[Begin[BeginOnly[BeginQuiet[ActiveB[PhaseB[Selected Enter]]]]]]].
 assert(TreePermit:SourceDeferredStageCallbacks.tree_permit(control beg)=Some(who,SourceDeferredRefCalls.popTree)).
 { unfold SourceDeferredStageCallbacks.tree_permit,control;rewrite ActiveB,PhaseB;reflexivity. }
 destruct(SourceSchedulerTreeFramedComplete.remove V who hash base gate ds jobs beg pop_next Begin BeginOnly TreePermit BeginQuiet)
 as[tree[TreeValid[TreeQuiet[TreeAdvance TreeRun]]]].
 assert(ActiveT:SourceSchedulerDeferredLock.active(control tree)=Some who)by(unfold control;rewrite(SourceDeferredRawFrames.advanced who _ _ TreeAdvance);exact ActiveB).
 pose proof(SourceDeferredCriticalAdvance.removed who _ _ TreeAdvance PhaseB)as PhaseT.
 change(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(control tree))=match SourceSchedulerTreeFramedComplete.selected V beg with None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end)in PhaseT.
 rewrite Selected in TreeQuiet,TreeRun,PhaseT.
 destruct(SourceSchedulerTreeFramedComplete.selected V s)as[key|]eqn:Pick.
 - assert(CountPermit:SourceDeferredStageCallbacks.count_permit(control tree)=Some(who,SourceSchedulerCountModifyCaller.callback SourceSchedulerCountModifyCaller.Subtract)).
   { unfold SourceDeferredStageCallbacks.count_permit;rewrite ActiveT,PhaseT;reflexivity. }
   destruct(SourceSchedulerCountStageProgress.complete V who hash base gate ds jobs tree SourceSchedulerCountModifyCaller.Subtract(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return(Some key)))TreeValid TreeQuiet CountPermit)
   as[count[CountValid[CountQuiet[CountAdvance CountRun]]]].
   assert(ActiveC:SourceSchedulerDeferredLock.active(control count)=Some who)by(unfold control;rewrite(SourceDeferredRawFrames.advanced who _ _ CountAdvance);exact ActiveT).
   pose proof(SourceDeferredCriticalAdvance.subtracted who _ _ key CountAdvance PhaseT)as PhaseC.
   destruct(SourceSchedulerTailFramedProgress.unlock V who hash base gate ds jobs count(Some key)(SourceDeferredCallerProgram.Return(Some key))CountValid CountQuiet ActiveC PhaseC)
   as[out[After[Ready[Finished UnlockRun]]]].
   exists out;split;[exact After|split;[exact Ready|]].
   eapply SourceSchedulerCountFramedProgress.append;[exact Enter|].
   eapply SourceSchedulerCountFramedProgress.append;[exact TreeRun|].
   eapply SourceSchedulerCountFramedProgress.append;[exact CountRun|exact UnlockRun].
 - destruct(SourceSchedulerTailFramedProgress.unlock V who hash base gate ds jobs tree None(SourceDeferredCallerProgram.Return None)TreeValid TreeQuiet ActiveT PhaseT)
   as[out[After[Ready[Finished UnlockRun]]]].
   exists out;split;[exact After|split;[exact Ready|]].
   eapply SourceSchedulerCountFramedProgress.append;[exact Enter|].
   eapply SourceSchedulerCountFramedProgress.append;[exact TreeRun|exact UnlockRun].
Qed.
End Payload.
End SourceSchedulerQueueCriticalComplete.
Print Assumptions SourceSchedulerQueueCriticalComplete.enqueued.
Print Assumptions SourceSchedulerQueueCriticalComplete.popped.
