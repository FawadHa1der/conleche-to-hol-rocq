(** Owner-selected strengthening of SourceSchedulerQueueActorEnqueueTreeFrame.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Source insert/remove interfaces specialize the common tree execution
    without changing either callback or the selected physical pop result. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorTreeTicks
 SourceSchedulerQueueActorTreeInstruction SourceSchedulerQueueActorTreeProgress SourceSchedulerTreeModifyCaller
 SourceDeferredCallerProgram SourceDeferredTreeModifyOnly SourceDeferredStageCallbacks SourceDeferredConcurrentRefs
 SourceDeferredRefCalls SourceSchedulerTreeFramedComplete SourceSchedulerDeferredLock.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueTreeProgress
 SourceSchedulerReleaseQueueTreeTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueTree.
Section Payload.
Context(V:Type)(who:nat).
Theorem insert hash base gate ds jobs s records next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Insert records next)->
 SourceDeferredStageCallbacks.tree_permit(SourceSchedulerReleaseQueueTreeTicks.stage V s)=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerReleaseQueueTreeTicks.stage V s)=Some(SourceSchedulerReleaseQueueTreeTicks.stage V out) /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Valid Quiet Only At Permit.
 destruct(SourceSchedulerReleaseQueueTreeProgress.complete V who hash base gate ds jobs s(SourceSchedulerQueueActorTreeInstruction.Insert records)(fun _=>next)Valid Quiet Only At Permit)
 as[out[Run[After[Ready[OutAt[Others[Stable Advance]]]]]]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split;[exact OutAt|split;[exact Advance|apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 Stable))]]]]].
Qed.
End Payload.
End SourceSchedulerReleaseQueueTree.
Print Assumptions SourceSchedulerReleaseQueueTree.insert.
