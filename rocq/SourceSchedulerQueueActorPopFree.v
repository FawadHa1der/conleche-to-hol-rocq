(** The complete literal popDeferred call preserves cursor and dependency
    counter eligibility for the enclosing nextReady caller. These facts
    come from the executed path, not new endpoint assumptions. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorPopCompleteFree SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCursorClaim SourceSchedulerQueueActorCursorTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCounterTicks SourceSchedulerRawDeferredState
 SourceSchedulerRoutedState SourceDeferredCallerProgram SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPopFree.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module PF:=SourceSchedulerQueueActorPopFrames.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerQueueActorCursorClaim.
Section Payload.
Context(V:Type).
Theorem counter_ready who s out:PF.Frame V s out->RE.Ready V who s->RE.Ready V who out.
Proof.
 intros[Global Rest]Before key cell At;apply Before with(key:=key).
 unfold CT.scheduler,CT.routing in *;rewrite<-Global;exact At.
Qed.
Theorem cursor_ready who s out:PF.Frame V s out->Claim.Available V who s->Claim.Available V who out.
Proof.
 intros[Global Rest]Before;unfold Claim.Available,SourceSchedulerQueueActorCursorTicks.reference,SourceSchedulerQueueActorCursorEntry.cursor,CT.scheduler,CT.routing in *.
 rewrite Global;exact Before.
Qed.
Theorem complete hash base gate ds jobs s who answer:
 AM.Valid V hash base gate ds jobs s->AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(AS.shared V s))=None->exists out result,
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return result) /\ AC.Free V who out /\ PF.Frame V s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(AS.shared V out))=None.
Proof.
 intros Before At Free Unowned;set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.Pop who s).
 assert(Enter:AM.Step V hash base gate ds jobs s entered)by(eapply AM.entry;[exact At|exact Free]).
 destruct(AM.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.Pop who s)as EntryAt.
 destruct(SourceSchedulerQueueActorPopCompleteFree.complete V who hash base gate ds jobs entered Valid Quiet Only(AC.entered_protocol V SourceSchedulerQueueActorCallEntry.Pop who s Free)EntryAt Unowned)
 as[out[result[Run[After[Ready[OutAt[Frame OutUnowned]]]]]]].
 assert(Execution:AM.Runs V hash base gate ds jobs s out)by(eapply AM.more;[exact Enter|apply AM.lift;exact Run]).
 exists out,result;split;[exact Execution|split;[eapply AM.history;eassumption|split;[exact OutAt|split]]].
 - eapply AC.finished;[exact Free|exact Run|exact OutAt].
 - split;assumption.
Qed.
End Payload.
End SourceSchedulerQueueActorPopFree.
Print Assumptions SourceSchedulerQueueActorPopFree.complete.
