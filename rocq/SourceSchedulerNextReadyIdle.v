(** The executed idle path retains all dependency/cursor eligibility and
    connects its actual replies to the literal nextReady control. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadyIdleTrace SourceSchedulerNextReadyTrace SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorIdlePathFramed SourceSchedulerQueueActorIdleExitFramed SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorPopFrames
 SourceSchedulerQueueActorPopFree SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCursorClaim
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCounterTicks SourceSchedulerLocalCursor
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceDeferredCallerProgram
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol SourceSchedulerRawDeferredExecution.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyIdle.
Module I:=SourceSchedulerQueueActorIdlePathFramed.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Module N:=SourceSchedulerNextReadyControl.
Module T:=SourceSchedulerNextReadyTrace.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module PF:=SourceSchedulerQueueActorPopFrames.
Module Pop:=SourceSchedulerQueueActorPopFree.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerQueueActorCursorClaim.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module W:=SourceSchedulerLocalCursor.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module Stop:=SourceSchedulerStopReference.
Module SP:=SourceSchedulerStopProgress.
Section Payload.
Context(V:Type).
Lemma block_frame s out who low high:PF.Frame V s out->W.blocks(CE.cursor V s)who=(low,high)->W.blocks(CE.cursor V out)who=(low,high).
Proof. intros[Global Rest]Block;unfold CE.cursor,CT.scheduler,CT.routing in *;rewrite Global;exact Block. Qed.
Theorem complete hash base gate ds jobs s who answer low high stop value:
 AM.Valid V hash base gate ds jobs s->RE.Ready V who s->Claim.Available V who s->
 AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->
 P.Good value stop->Stop.Safe stop->SP.Available who stop->exists out stopOut events stopped count,
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(AS.shared V s)(AS.shared V out) /\
 Stop.Runs stop events stopOut /\ P.threads stopOut who=P.Returned(inl stopped) /\ Stop.Safe stopOut /\ (exists last,P.Good last stopOut) /\
 AM.Valid V hash base gate ds jobs out /\ RE.Ready V who out /\ Claim.Available V who out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return(I.returned answer count)) /\
 (if I.sleeping count then MP.phase V who(AS.shared V out)=M.Sleeping else AC.Free V who out) /\
 M.owner(MP.mutex V(AS.shared V out))=None /\ W.blocks(CE.cursor V out)who=(low,high) /\
 T.Runs(length ds)(N.mkState low high N.Request)(IT.events stopped count)(IT.endpoint low high count) /\ PF.Frame V s out.
Proof.
 intros Before Ready Available At Free Block Unowned Good Safe StopAvailable.
 destruct(I.complete V hash base gate ds jobs(length ds)low high s who answer stop value Before At Free Unowned Good Safe StopAvailable)
 as[locked[checked[out[stopOut[events[stopped[count[choice[Enter[StopRun[Reply[AfterStop[Last[Source[Read[Leave[After[Physical[OutAt[Phase[OutUnowned[Exit Frame]]]]]]]]]]]]]]]]]]]]]].
 exists out,stopOut,events,stopped,count.
 split;[exact Physical|split;[exact StopRun|split;[exact Reply|split;[exact AfterStop|split;[exact Last|split;[exact After|split]]]]]].
 - eapply Pop.counter_ready;eassumption.
 - split;[eapply Pop.cursor_ready;eassumption|split;[exact OutAt|split]].
   + unfold SourceSchedulerQueueActorIdleExitFramed.result_phase in Phase;destruct(I.sleeping count);[exact Phase|unfold AC.Free;rewrite Phase;right;reflexivity].
   + split;[exact OutUnowned|split;[eapply block_frame;eassumption|split;[eapply IT.complete;exact Source|exact Frame]]].
Qed.
End Payload.
End SourceSchedulerNextReadyIdle.
Print Assumptions SourceSchedulerNextReadyIdle.complete.
