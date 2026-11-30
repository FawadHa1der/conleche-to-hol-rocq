(** Literal queue calls may run between idle-worker phases. Their
    progress uses only the selected caller's free phase; no condition
    excludes other sleeping workers. Completion derives that caller's
    free phase again from its actual commands and returned continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientExecution SourceDeferredCallerProgram
 SourceDeferredCallerLockGrammar SourceSchedulerQueueActorCallerProtocol
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCallsComplete SourceSchedulerQueueActorPopLocal
 SourceSchedulerRoutedState SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceSchedulerRawDeferredState.
Import ListNotations.
From ConLeche Require Import SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorEnqueueCallFrame SourceSchedulerQueueActorEnqueueFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCollectedFrame.
Section Payload.
Context(V:Type).
Theorem collected hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who))) /\ SourceSchedulerQueueActorAmbientCalls.Free V who out /\ SourceSchedulerQueueActorEnqueueFrames.Frame V who(firstn 1(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who))s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None.
Proof.
 intros Before At Phase Unowned;set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.CollectedRelease who s).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s entered)by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Phase]).
 destruct(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.CollectedRelease who s)as EntryAt.
 change(SourceSchedulerQueueActorState.actors V entered who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)))in EntryAt.
 pose proof(SourceSchedulerQueueActorAmbientCalls.entered_protocol V SourceSchedulerQueueActorCallEntry.CollectedRelease who s Phase)as OwnProtocol.
 destruct(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)as[|first[|second rest]]eqn:Local.
 - exists entered;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|constructor]|split;[exact EntryAt|split;[exact Phase|]]].
   split;[split;[reflexivity|split;[exact Local|reflexivity]]|exact Unowned].
 - exists entered;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|constructor]|split;[exact EntryAt|split;[exact Phase|]]].
   split;[split;[reflexivity|split;[exact Local|reflexivity]]|exact Unowned].
 - assert(Layout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V entered))who=[first]++second::rest).
   { change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=first::second::rest);exact Local. }
   destruct(SourceSchedulerQueueActorEnqueueCallFrame.enqueue V who hash base gate ds jobs entered [first](second::rest)(Some first)(length(second::rest))Valid Quiet Only OwnProtocol EntryAt Finite Unowned Layout)
   as[out[Run[After[Ready[OutAt[Frame Owner]]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|apply SourceSchedulerQueueActorAmbientExecution.lift;exact Run]|split;[exact OutAt|]].
   split;[eapply SourceSchedulerQueueActorAmbientCalls.finished;[exact Phase|exact Run|exact OutAt]|split;[exact Frame|exact Owner]].
Qed.
End Payload.
End SourceSchedulerQueueActorCollectedFrame.
Print Assumptions SourceSchedulerQueueActorCollectedFrame.collected.
