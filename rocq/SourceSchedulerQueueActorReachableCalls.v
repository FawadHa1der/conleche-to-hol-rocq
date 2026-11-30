(** Complete source queue calls after initialized simultaneous histories.
    Actor/reference invariants, mutex eligibility, tree discipline and finite
    waiter support are derived from initialization. A free mutex and the
    actual source buffer layout remain the local call entry conditions.
    Collected release begins after the dependent-count collection loop. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorCallsComplete
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexExecution
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerMutex
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReachableCalls.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueue hash base gate ds jobs programs s kept records answer notices:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.enqueue records answer notices)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer).
Proof.
 intros Programs History At Free Layout.
 destruct(SourceSchedulerQueueActorExecution.initialized V hash base gate ds jobs programs s History)as[Valid[Quiet Physical]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.initially_only V hash base gate ds jobs programs s History)as Only.
 pose proof(SourceSchedulerQueueActorPhysicalHistory.finite_mutex V hash base gate ds jobs programs s History)as Finite.
 pose proof(SourceSchedulerQueueActorMutexExecution.initialized V hash base gate ds jobs programs s Programs History who)as Protocol.
 destruct(SourceSchedulerQueueActorCallsComplete.enqueue V who hash base gate ds jobs s kept records answer notices Valid Quiet Only Protocol At Finite Free Layout)
 as[out[Run[After[Ready OutAt]]]];exists out;split;assumption.
Qed.
Theorem pop hash base gate ds jobs programs s:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceDeferredCallerProgram.pop->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out result,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return result).
Proof.
 intros Programs History At Free.
 destruct(SourceSchedulerQueueActorExecution.initialized V hash base gate ds jobs programs s History)as[Valid[Quiet Physical]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.initially_only V hash base gate ds jobs programs s History)as Only.
 pose proof(SourceSchedulerQueueActorMutexExecution.initialized V hash base gate ds jobs programs s Programs History)as Protocols.
 destruct(SourceSchedulerQueueActorCallsComplete.pop V who hash base gate ds jobs s Valid Quiet Only Protocols At Free)
 as[out[result[Run[After[Ready OutAt]]]]];exists out,result;split;assumption.
Qed.
Theorem defer hash base gate ds jobs programs s kept key:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.defer key)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++[key]->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None).
Proof. intros Programs History At Free Layout;exact(enqueue hash base gate ds jobs programs s kept [key] None 1 Programs History At Free Layout). Qed.
Theorem collected_release hash base gate ds jobs programs s local:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release local)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=local->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error local)).
Proof.
 intros Programs History At Free Layout;destruct local as[|first[|second rest]].
 - exists s;split;[constructor|exact At].
 - exists s;split;[constructor|exact At].
 - exact(enqueue hash base gate ds jobs programs s [first](second::rest)(Some first)(length(second::rest))Programs History At Free Layout).
Qed.
End Payload.
End SourceSchedulerQueueActorReachableCalls.
Print Assumptions SourceSchedulerQueueActorReachableCalls.enqueue.
Print Assumptions SourceSchedulerQueueActorReachableCalls.pop.
Print Assumptions SourceSchedulerQueueActorReachableCalls.defer.
Print Assumptions SourceSchedulerQueueActorReachableCalls.collected_release.
