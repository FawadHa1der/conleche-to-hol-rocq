(** Owner-selected strengthening of SourceSchedulerQueueActorUnlockFrame.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Actual pop unlock retains all dependency and cursor data. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorTreeTicks
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish SourceSchedulerDeferredTailCaller SourceSchedulerDeferredActions
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerMutexFinite SourceDeferredMutexProjection SourceDeferredCriticalStages.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueTreeTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueUnlock.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex s:=SourceSchedulerDeferredLock.mutex(SourceSchedulerReleaseQueueTreeTicks.stage V s).
Theorem unlock hash base gate ds jobs s answer next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Unlock next)->
 SourceSchedulerDeferredLock.active(SourceSchedulerReleaseQueueTreeTicks.stage V s)=Some who->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerReleaseQueueTreeTicks.stage V s))=SourceDeferredCriticalStages.Finished answer->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=None /\ SourceSchedulerQueueActorPopFrames.Frame V s out /\ SourceSchedulerMutex.owner(mutex out)=None.
Proof.
 intros Valid Quiet At Active Phase;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(proj1(proj1(proj2 Shared)))as CtlValid;change(SourceSchedulerDeferredLock.Valid(SourceSchedulerReleaseQueueTreeTicks.stage V s))in CtlValid.
 pose proof(SourceSchedulerDeferredLock.writer_owns _ who CtlValid Active)as Held.
 pose proof(proj2(proj2 CtlValid))as Own;rewrite Active in Own.
 assert(Unlock:SourceSchedulerMutex.unlock who(mutex s)=Some(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)).
 { unfold SourceSchedulerMutex.unlock,mutex;rewrite Own,Held,Nat.eqb_refl;reflexivity. }
 set(final:=SourceSchedulerDeferredLock.mkState(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)(SourceSchedulerDeferredLock.queue(SourceSchedulerReleaseQueueTreeTicks.stage V s))None).
 assert(Finish:SourceSchedulerDeferredLock.finish who(SourceSchedulerReleaseQueueTreeTicks.stage V s)=Some final).
 { unfold SourceSchedulerDeferredLock.finish;rewrite Active,Phase,Nat.eqb_refl;
   change(match SourceSchedulerMutex.unlock who(mutex s)with Some result=>Some(SourceSchedulerDeferredLock.mkState result(SourceSchedulerDeferredLock.queue(SourceSchedulerReleaseQueueTreeTicks.stage V s))None)|None=>None end=Some final);rewrite Unlock;reflexivity. }
 set(sharedout:=SourceSchedulerRawDeferredState.mkState V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s)))None).
 unfold SourceSchedulerReleaseQueueTreeTicks.stage,SourceSchedulerQueueActorExecution.raw in Finish.
 assert(Call:SourceSchedulerRawDeferredFinish.finish V who(SourceSchedulerQueueActorState.shared V s)=Some sharedout)by(unfold SourceSchedulerRawDeferredFinish.finish;rewrite Finish;reflexivity).
 set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V sharedout next)).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.tail;apply SourceSchedulerDeferredTailCaller.unlock;exact Call. }
 destruct(SourceSchedulerReleaseQueueTrace.one V who hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|constructor]|split;[exact After|split;[exact Ready|split;[unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity|split;[reflexivity|split;[apply SourceSchedulerQueueActorPopFrames.routing;reflexivity|reflexivity]]]]]].
Qed.
End Payload.
End SourceSchedulerReleaseQueueUnlock.
Print Assumptions SourceSchedulerReleaseQueueUnlock.unlock.
