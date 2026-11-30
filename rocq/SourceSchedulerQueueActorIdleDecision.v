(** The locked nextReady test is driven by actual retained reference
    replies. A true stop reply skips deferredN entirely; a false reply
    executes its real count read and selects wait exactly for zero.
    The whole scheduler mutex stays unchanged through both reads.
    These finite paths establish the source test; enclosing lock/wait
    placement and the concurrent stop notification remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorIdleRead SourceSchedulerReadFramedProgress
 SourceSchedulerRawDeferredExecution SourceDeferredCallerProgram SourceSchedulerStopReference
 SourceSchedulerStopProgress SourceTypedRefProtocol SourceSchedulerNextReadyControl.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorIdleDecision.
Definition SourcePath n low high stopped count after:=exists middle,
 SourceSchedulerNextReadyControl.advance n(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.LockedStop)(SourceSchedulerNextReadyControl.ReadStop stopped)=Some middle /\
 match count with
 |None=>stopped=true /\ after=middle
 |Some value=>stopped=false /\ SourceSchedulerNextReadyControl.advance n middle(SourceSchedulerNextReadyControl.ReadCount value)=Some after end.
Section Payload.
Context(V:Type).
Definition ReadPath hash base gate ds jobs who s count out:=match count with
 |None=>out=s
 |Some value=>SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorIdleRead.enter V who s)out /\
   SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some value))end.
Theorem complete hash base gate ds jobs n low high s who answer stop value:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceTypedRefProtocol.Good value stop->SourceSchedulerStopReference.Safe stop->SourceSchedulerStopProgress.Available who stop->exists stopOut events out stopped count after,
 SourceSchedulerStopReference.Runs stop events stopOut /\ SourceTypedRefProtocol.threads stopOut who=SourceTypedRefProtocol.Returned(inl stopped) /\
 SourceSchedulerStopReference.Safe stopOut /\ (exists last,SourceTypedRefProtocol.Good last stopOut) /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourcePath n low high stopped count after /\ ReadPath hash base gate ds jobs who s count out.
Proof.
 intros Before At Good Safe Available.
 destruct(SourceSchedulerStopProgress.get stop who value Good Safe Available)as[events[stopOut[stopped[StopRun[Bound[Reply[AfterStop[last Last]]]]]]]].
 destruct stopped.
 - exists stopOut,events,s,true,None,(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Unlock).
   split;[exact StopRun|split;[exact Reply|split;[exact AfterStop|split;[exists last;exact Last|]]]].
   split;[exact Before|split;[apply SourceSchedulerReadFramedProgress.stable_refl|split;[constructor|split]]].
   + exists(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Unlock);split;[reflexivity|split;reflexivity].
   + reflexivity.
 - destruct(SourceSchedulerQueueActorIdleRead.complete V hash base gate ds jobs s who answer Before At)as[out[count[Run[After[OutAt[Stable[Physical Others]]]]]]].
   exists stopOut,events,out,false,(Some count),(SourceSchedulerNextReadyControl.mkState low high(if count=?0 then SourceSchedulerNextReadyControl.Wait else SourceSchedulerNextReadyControl.Unlock)).
   split;[exact StopRun|split;[exact Reply|split;[exact AfterStop|split;[exists last;exact Last|]]]].
   split;[exact After|split;[exact Stable|split;[exact Physical|split]]].
   + exists(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.LockedCount);split;[reflexivity|split;reflexivity].
   + split;assumption.
Qed.
End Payload.
End SourceSchedulerQueueActorIdleDecision.
Print Assumptions SourceSchedulerQueueActorIdleDecision.complete.
