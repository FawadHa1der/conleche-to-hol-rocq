(** Literal popDeferred starts the actual source queue program and retains
    every selected command and physical reference tick until its return.
    Record frames are derived at every step, so this call can be lifted
    into the pending-caller runtime without an ambient-history premise. *)
From ConLeche Require Import SourceSchedulerQueueSelectedPopComplete SourceSchedulerReleaseQueueTrace
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueCommandRecords SourceSchedulerRecordTrace
 SourceSchedulerQueueActorPopFrames SourceDeferredCallerProgram SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceSchedulerControlledPop.
Section Payload.
Context(V:Type).
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate:nat)(ds:list Syntax.Declaration)(jobs who:nat).
Definition Call before after answer:=exists previous,
 SourceSchedulerQueueActorState.actors V before who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous) /\
 SourceSchedulerQueueActorAmbientCalls.Free V who before /\
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs
  (SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.Pop who before)after /\
 SourceSchedulerQueueActorState.actors V after who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer).
Theorem selected_records before after:
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs before after->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs before after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 eapply SourceSchedulerRecordTrace.ambient_more.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive.
   exact(SourceSchedulerReleaseQueueTrace.actual_one V who hash base gate ds jobs s mid First).
 - destruct First;try reflexivity;eapply SourceSchedulerQueueCommandRecords.selected;exact H.
 - exact IH.
Qed.
Theorem actual before after answer:Call before after answer->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs before after.
Proof.
 intros[previous[At[Free[Body Returned]]]].
 eapply SourceSchedulerRecordTrace.ambient_more.
 - eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free].
 - reflexivity.
 - exact(selected_records _ _ Body).
Qed.
Theorem complete before previous:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->
 SourceSchedulerQueueActorState.actors V before who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free V who before->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V before))=None->
 exists after answer,Call before after answer /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs after /\
 SourceSchedulerQueueActorAmbientCalls.Free V who after /\
 SourceSchedulerQueueActorPopFrames.Frame V before after /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V after))=None.
Proof.
 intros Before At Free Unowned.
 set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.Pop who before).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs before entered)
  by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free]).
 destruct(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs _ _ Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.Pop who before)as EntryAt.
 destruct(SourceSchedulerQueueSelectedPopComplete.complete V who hash base gate ds jobs entered Valid Quiet Only
  (SourceSchedulerQueueActorAmbientCalls.entered_protocol V SourceSchedulerQueueActorCallEntry.Pop who before Free)EntryAt Unowned)
  as[after[answer[Body[After[Ready[OutAt[Frame Owner]]]]]]].
 assert(Actual:Call before after answer)by(exists previous;split;[exact At|split;[exact Free|split;assumption]]).
 exists after,answer;split;[exact Actual|split].
 - eapply SourceSchedulerQueueActorAmbientExecution.history;
   [apply SourceSchedulerRecordTrace.ambient_actual;exact(actual _ _ _ Actual)|exact Before].
 - split.
   + eapply SourceSchedulerQueueActorAmbientCalls.finished;
     [exact Free|exact(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Body)|exact OutAt].
   + split;assumption.
Qed.
End Payload.
End SourceSchedulerControlledPop.
Print Assumptions SourceSchedulerControlledPop.actual.
Print Assumptions SourceSchedulerControlledPop.complete.
