(** Selected-command strengthening for nextReady: preserve the actual
    caller and primitive ticks through popDeferred, without a generic routing step. *)
(** Actual pop transaction entry preserves dependency and cursor state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorTreeTicks SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerFramedEntry SourceSchedulerRoutedState SourceSchedulerDeferredCallerState SourceDeferredCallerProgram
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceSchedulerMutex SourceDeferredCriticalStages SourceSchedulerTreeFramedComplete.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerQueueSelectedPopEntry.
Section Payload.
Context(V:Type)(who:nat).
Theorem pop hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Remove next)->
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some who->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Remove next) /\ SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V out)=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V out))=SourceDeferredCriticalStages.PopTree /\
 SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V s) /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Valid Quiet At Idle Own;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)who Shared Idle Own)as[nextShared[Entry Good]].
 set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V nextShared(SourceDeferredCallerProgram.Remove next))).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.pop_setup;[exact Idle|exact Own|exact Entry]. }
 destruct(SourceSchedulerReleaseQueueTrace.one V who hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 destruct(SourceSchedulerFramedEntry.pop_view V who(SourceSchedulerQueueActorState.shared V s)nextShared Entry)as[Refs[Active[Phase Selected]]].
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|constructor]|split;[exact After|split;[exact Ready|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact Active|split;[exact Phase|split;[exact Selected|exact(SourceSchedulerQueueActorPopFrames.entry V who _ _ Entry)]]].
Qed.
End Payload.
End SourceSchedulerQueueSelectedPopEntry.
Print Assumptions SourceSchedulerQueueSelectedPopEntry.pop.
