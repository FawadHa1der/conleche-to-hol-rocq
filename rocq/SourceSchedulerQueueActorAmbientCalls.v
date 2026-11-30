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
Unset Implicit Arguments.
Module SourceSchedulerQueueActorAmbientCalls.
Section Payload.
Context(V:Type).
Definition Free who s:=SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s)).
Theorem entered_protocol call who s:Free who s->SourceSchedulerQueueActorCallerProtocol.Valid V who(SourceSchedulerQueueActorCallEntry.enter V call who s).
Proof. intro Phase;unfold SourceSchedulerQueueActorCallerProtocol.Valid;rewrite SourceSchedulerQueueActorCallEntry.selected_caller;exists SourceDeferredCallerLockGrammar.Free;split;[apply SourceSchedulerQueueActorCallEntry.typed|exact Phase]. Qed.
Theorem finished call who hash base gate ds jobs s out answer:
 Free who s->SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorCallEntry.enter V call who s)out->
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->Free who out.
Proof.
 intros Phase Run At;eapply SourceSchedulerQueueActorCallerProtocol.returned;[eapply SourceSchedulerQueueActorCallerProtocol.history;[exact Run|apply entered_protocol;exact Phase]|exact At].
Qed.
Theorem collected hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->Free who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who))) /\ Free who out.
Proof.
 intros Before At Phase Unowned;set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.CollectedRelease who s).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s entered)by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Phase]).
 destruct(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.CollectedRelease who s)as EntryAt.
 change(SourceSchedulerQueueActorState.actors V entered who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)))in EntryAt.
 pose proof(entered_protocol SourceSchedulerQueueActorCallEntry.CollectedRelease who s Phase)as OwnProtocol.
 destruct(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)as[|first[|second rest]]eqn:Local.
 - exists entered;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|constructor]|split;[exact EntryAt|exact Phase]].
 - exists entered;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|constructor]|split;[exact EntryAt|exact Phase]].
 - assert(Layout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V entered))who=[first]++second::rest).
   { change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=first::second::rest);exact Local. }
   destruct(SourceSchedulerQueueActorCallsComplete.enqueue V who hash base gate ds jobs entered [first](second::rest)(Some first)(length(second::rest))Valid Quiet Only OwnProtocol EntryAt Finite Unowned Layout)
   as[out[Run[After[Ready OutAt]]]].
   exists out;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|apply SourceSchedulerQueueActorAmbientExecution.lift;exact Run]|split;[exact OutAt|]].
   eapply finished;[exact Phase|exact Run|exact OutAt].
Qed.
Theorem pop hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->Free who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out result,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return result) /\ Free who out.
Proof.
 intros Before At Phase Unowned;set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.Pop who s).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s entered)by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Phase]).
 destruct(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.Pop who s)as EntryAt.
 destruct(SourceSchedulerQueueActorPopLocal.complete V who hash base gate ds jobs entered Valid Quiet Only(entered_protocol SourceSchedulerQueueActorCallEntry.Pop who s Phase)EntryAt Unowned)
 as[out[result[Run[After[Ready OutAt]]]]].
 exists out,result;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|apply SourceSchedulerQueueActorAmbientExecution.lift;exact Run]|split;[exact OutAt|]].
 eapply finished;[exact Phase|exact Run|exact OutAt].
Qed.
End Payload.
End SourceSchedulerQueueActorAmbientCalls.
Print Assumptions SourceSchedulerQueueActorAmbientCalls.collected.
Print Assumptions SourceSchedulerQueueActorAmbientCalls.pop.
