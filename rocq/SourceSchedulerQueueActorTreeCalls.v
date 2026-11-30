(** Source insert/remove interfaces specialize the common tree execution
    without changing either callback or the selected physical pop result. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorTreeTicks
 SourceSchedulerQueueActorTreeInstruction SourceSchedulerQueueActorTreeProgress SourceSchedulerTreeModifyCaller
 SourceDeferredCallerProgram SourceDeferredTreeModifyOnly SourceDeferredStageCallbacks SourceDeferredConcurrentRefs
 SourceDeferredRefCalls SourceSchedulerTreeFramedComplete SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTreeCalls.
Section Payload.
Context(V:Type)(who:nat).
Theorem insert hash base gate ds jobs s records next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Insert records next)->
 SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(SourceSchedulerQueueActorTreeTicks.stage V out).
Proof.
 intros Valid Quiet Only At Permit.
 destruct(SourceSchedulerQueueActorTreeProgress.complete V who hash base gate ds jobs s(SourceSchedulerQueueActorTreeInstruction.Insert records)(fun _=>next)Valid Quiet Only At Permit)
 as[out[Run[After[Ready[OutAt[Others[Stable Advance]]]]]]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split;[exact OutAt|exact Advance]]]].
Qed.
Theorem remove hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Remove next)->
 SourceDeferredStageCallbacks.tree_permit(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(who,SourceDeferredRefCalls.popTree)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s))) /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerQueueActorTreeTicks.stage V s)=Some(SourceSchedulerQueueActorTreeTicks.stage V out).
Proof.
 intros Valid Quiet Only At Permit.
 destruct(SourceSchedulerQueueActorTreeProgress.complete V who hash base gate ds jobs s SourceSchedulerQueueActorTreeInstruction.Remove
 (fun answer=>match answer with inl _=>SourceDeferredCallerProgram.Return None|inr selected=>next selected end)Valid Quiet Only At Permit)
 as[out[Run[After[Ready[OutAt[Others[Stable Advance]]]]]]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split;[exact OutAt|exact Advance]]]].
Qed.
End Payload.
End SourceSchedulerQueueActorTreeCalls.
Print Assumptions SourceSchedulerQueueActorTreeCalls.remove.
