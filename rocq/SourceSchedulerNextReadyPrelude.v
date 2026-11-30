(** The actual initial stop get and optional popDeferred of nextReady.
    A true returned stop value skips the pop; a false reply runs the
    literal pop and supplies its actual result to the source continuation.
    Cursor and dependency state are preserved for the following branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerStopReference SourceSchedulerStopProgress
 SourceSchedulerNextReadyControl SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorPopFree SourceSchedulerQueueActorPopFrames
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyPrelude.
Module P:=SourceTypedRefProtocol.
Module Stop:=SourceSchedulerStopReference.
Module SP:=SourceSchedulerStopProgress.
Module N:=SourceSchedulerNextReadyControl.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module Pop:=SourceSchedulerQueueActorPopFree.
Module PF:=SourceSchedulerQueueActorPopFrames.
Definition returned old(popped:option(option nat)):=match popped with None=>old|Some result=>result end.
Definition ControlPath n low high stopped popped choice:=exists middle,
 N.advance n(N.mkState low high N.Stop)(N.ReadStop stopped)=Some middle /\
 match popped with
 |None=>stopped=true /\ choice=middle
 |Some result=>stopped=false /\ N.advance n middle(N.Popped result)=Some choice end.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer low high stop value:
 AM.Valid V hash base gate ds jobs s->AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(AS.shared V s))=None->
 P.Good value stop->Stop.Safe stop->SP.Available who stop->exists events stopOut stopped popped out choice,
 Stop.Runs stop events stopOut /\ P.threads stopOut who=P.Returned(inl stopped) /\ Stop.Safe stopOut /\ (exists last,P.Good last stopOut) /\
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return(returned answer popped)) /\ AC.Free V who out /\ PF.Frame V s out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(AS.shared V out))=None /\
 ControlPath(length ds)low high stopped popped choice.
Proof.
 intros Valid At Free Unowned Good Safe Available.
 destruct(SP.get stop who value Good Safe Available)as[events[stopOut[stopped[StopRun[Bound[Reply[SafeOut Last]]]]]]].
 destruct stopped.
 - exists events,stopOut,true,None,s,(N.mkState low high(N.Returned None)).
   split;[exact StopRun|split;[exact Reply|split;[exact SafeOut|split;[exact Last|split;[constructor|split;[exact Valid|split;[exact At|split;[exact Free|split]]]]]]]].
   + apply PF.raw_refl.
   + split;[exact Unowned|exists(N.mkState low high(N.Returned None));split;[reflexivity|split;reflexivity]].
 - destruct(Pop.complete V hash base gate ds jobs s who answer Valid At Free Unowned)as[out[result[Run[After[OutAt[OutFree[Frame OutUnowned]]]]]]].
   exists events,stopOut,false,(Some result),out,(N.mkState low high(match result with Some key=>N.Returned(Some key)|None=>N.Cursor end)).
   split;[exact StopRun|split;[exact Reply|split;[exact SafeOut|split;[exact Last|split;[exact Run|split;[exact After|split;[exact OutAt|split;[exact OutFree|split;[exact Frame|]]]]]]]]].
   split;[exact OutUnowned|exists(N.mkState low high N.Pop);split;[reflexivity|split;[reflexivity|destruct result;reflexivity]]].
Qed.
End Payload.
End SourceSchedulerNextReadyPrelude.
Print Assumptions SourceSchedulerNextReadyPrelude.complete.
