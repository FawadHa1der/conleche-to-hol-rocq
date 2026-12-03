(** Owner-selected strengthening of SourceSchedulerQueueActorEnqueueEntryFrame.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Transaction reservation is an actual selected source setup step.
    Ready-buffer ownership supplies enqueue availability; the computed
    entry sets the exact critical stage without invoking either reference. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorTreeTicks SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerFramedEntry SourceSchedulerRoutedState SourceSchedulerDeferredCallerState SourceDeferredCallerProgram
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceSchedulerMutex SourceDeferredCriticalStages SourceSchedulerTreeFramedComplete.
From ConLeche Require Import SourceSchedulerQueueActorEnqueueFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueTreeTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueEntry.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueue hash base gate ds jobs s kept records next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Insert records next)->
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerReleaseQueueTreeTicks.stage V s))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Insert records next) /\ SourceSchedulerDeferredLock.active(SourceSchedulerReleaseQueueTreeTicks.stage V out)=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerReleaseQueueTreeTicks.stage V out))=SourceDeferredCriticalStages.EnqueueTree records /\ SourceSchedulerQueueActorEnqueueFrames.Frame V who kept s out.
Proof.
 intros Valid Quiet At Idle Own Layout;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)who kept records Shared Idle Own Layout)as[nextShared[Entry Good]].
 set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V nextShared(SourceDeferredCallerProgram.Insert records next))).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.enqueue_setup;[exact Idle|exact Own|exact Layout|exact Entry]. }
 destruct(SourceSchedulerReleaseQueueTrace.one V who hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 destruct(SourceSchedulerFramedEntry.enqueue_view V who(SourceSchedulerQueueActorState.shared V s)kept records nextShared Entry)as[Refs[Active Phase]].
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|constructor]|split;[exact After|split;[exact Ready|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact Active|split;[exact Phase|exact(SourceSchedulerQueueActorEnqueueFrames.entry V who kept records _ _ Entry)]].
Qed.
End Payload.
End SourceSchedulerReleaseQueueEntry.
Print Assumptions SourceSchedulerReleaseQueueEntry.enqueue.
