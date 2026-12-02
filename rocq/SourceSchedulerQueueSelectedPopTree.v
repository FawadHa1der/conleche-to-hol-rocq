(** Selected-command strengthening for nextReady: preserve the actual
    caller and primitive ticks through popDeferred, without a generic routing step. *)
(** Actual tree removal preserves dependency scheduler and release buffers. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorTreeTicks
 SourceSchedulerQueueActorTreeInstruction SourceSchedulerReleaseQueueTreeProgress SourceSchedulerTreeModifyCaller
 SourceDeferredCallerProgram SourceDeferredTreeModifyOnly SourceDeferredStageCallbacks SourceDeferredConcurrentRefs
 SourceDeferredRefCalls SourceSchedulerTreeFramedComplete SourceSchedulerDeferredLock.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerQueueSelectedPopTree.
Section Payload.
Context(V:Type)(who:nat).
Theorem remove hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Remove next)->
 SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(who,SourceDeferredRefCalls.popTree)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))) /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(SourceSchedulerQueueActorTreeTicks.stage V out) /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Valid Quiet Only At Permit.
 destruct(SourceSchedulerReleaseQueueTreeProgress.complete V who hash base gate ds jobs s SourceSchedulerQueueActorTreeInstruction.Remove
 (fun answer=>match answer with inl _=>SourceDeferredCallerProgram.Return None|inr selected=>next selected end)Valid Quiet Only At Permit)
 as[out[Run[After[Ready[OutAt[Others[Stable Advance]]]]]]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split;[exact OutAt|split;[exact Advance|apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 Stable))]]]]].
Qed.
End Payload.
End SourceSchedulerQueueSelectedPopTree.
Print Assumptions SourceSchedulerQueueSelectedPopTree.remove.
