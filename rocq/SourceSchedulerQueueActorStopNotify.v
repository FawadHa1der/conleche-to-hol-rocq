(** The concrete stopWorkers synchronization prefix: store true in
    the actual stop reference, acquire/release the scheduler mutex, then
    notify every sleeper without granting ownership. Every worker is
    non-sleeping at the notification endpoint. This constructive path
    assumes an available mutex; late-worker lost-wakeup exclusion, the
    optional promise-resolution walk and task drain are separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleEntry SourceSchedulerQueueActorIdleExit SourceSchedulerQueueActorNotifyAll
 SourceSchedulerQueueActorAmbientProjection SourceSchedulerQueueActorMutexProtocol SourceDeferredCallerProgram
 SourceDeferredCallerLockGrammar SourceSchedulerMutex SourceSchedulerRawDeferredExecution
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorStopNotify.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer stop value:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceTypedRefProtocol.Good value stop->SourceSchedulerStopReference.Safe stop->SourceSchedulerStopProgress.Available who stop->exists stopOut prefix out,
 SourceSchedulerStopReference.Runs stop(prefix++[SourceTypedRefProtocol.Swapped who value true])stopOut /\ SourceTypedRefProtocol.Good true stopOut /\ SourceSchedulerStopReference.Safe stopOut /\
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)) /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\
 (forall observer,SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V out)<>SourceSchedulerMutex.Sleeping).
Proof.
 intros Before At Phase Unowned StopGood StopSafe Available.
 destruct(SourceSchedulerStopProgress.stop stop who value StopGood StopSafe Available)as[prefix[stopOut[StopRun[Bound[StopReply[Stopped SafeOut]]]]]].
 destruct(SourceSchedulerQueueActorIdleEntry.complete V hash base gate ds jobs s who answer Before At Phase Unowned)
 as[locked[Enter[LockedValid[LockedAt[Held[NoTransaction Inactive]]]]]].
 destruct(SourceSchedulerQueueActorIdleExit.complete V hash base gate ds jobs locked who answer false LockedValid LockedAt Held NoTransaction)
 as[released[Leave[ReleasedValid[ReleasedAt[ReleasedPhase[Free Transaction]]]]]].
 assert(ReleasedFree:SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V released)))by(right;exact ReleasedPhase).
 destruct(SourceSchedulerQueueActorNotifyAll.complete V hash base gate ds jobs released who answer ReleasedValid ReleasedAt ReleasedFree)
 as[out[Signal[After[OutPhase[Owner[Locals[Phases Wake]]]]]]].
 assert(Run:SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Enter|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Leave|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Signal|constructor]]]. }
 exists stopOut,prefix,out;split;[exact StopRun|split;[exact Stopped|split;[exact SafeOut|split;[exact Run|split;[exact After|]]]]].
 split;[eapply SourceSchedulerQueueActorAmbientProjection.history;[exact Run|exact Before]|split;[rewrite Locals;exact ReleasedAt|split;[exact OutPhase|split;[rewrite Owner;exact Free|]]]].
 intro observer;rewrite Phases;destruct(SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V released));discriminate.
Qed.
End Payload.
End SourceSchedulerQueueActorStopNotify.
Print Assumptions SourceSchedulerQueueActorStopNotify.complete.
