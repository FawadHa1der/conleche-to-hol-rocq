(** Selected source commands preserve their actor's mutex protocol.
    Pure dispatch has an exact shared-state equality; actual lock and
    tail instructions are checked using their physical operations. *)
From ConLeche Require Import SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexLocalSteps
 SourceSchedulerQueueActorCommands SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerState
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller
 SourceSchedulerDeferredLockCaller SourceSchedulerDeferredTailCaller SourceSchedulerRawDeferredEntry
 SourceDeferredTransactionRouting SourceSchedulerRoutedQueue SourceSchedulerRawDeferredState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexCommands.
Section Payload.
Context(V:Type)(who:nat).
Theorem pure hash base gate ds jobs s out:
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->SourceSchedulerDeferredCallerState.shared V out=SourceSchedulerDeferredCallerState.shared V s->
 SourceSchedulerQueueActorMutexProtocol.Valid V who s->SourceSchedulerQueueActorMutexProtocol.Valid V who out.
Proof.
 intro Run;destruct Run;intros Same Before;try exact Before.
 - change(SourceSchedulerQueueActorMutexProtocol.Running(SourceSchedulerCountReadCaller.view V s)(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountReadCaller.shared V s)))in Before;unfold SourceSchedulerCountReadCaller.view in Before;rewrite H in Before;exact Before.
 - change(SourceSchedulerQueueActorMutexProtocol.Running(SourceSchedulerTreeModifyCaller.view V s)(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerTreeModifyCaller.shared V s)))in Before;unfold SourceSchedulerTreeModifyCaller.view in Before;rewrite H in Before;exact Before.
 - change(SourceSchedulerQueueActorMutexProtocol.Running(SourceSchedulerCountModifyCaller.view V s)(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountModifyCaller.shared V s)))in Before;unfold SourceSchedulerCountModifyCaller.view in Before;rewrite H in Before;exact Before.
 - cbn[SourceSchedulerQueueActorMutexProtocol.Valid]in Before;rewrite H in Before;exact Before.
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.read V who hash base gate ds jobs);[exact H|cbn[SourceSchedulerDeferredCallerState.shared]in Same;rewrite Same;reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.tree V who hash base gate ds jobs);[exact H|cbn[SourceSchedulerDeferredCallerState.shared]in Same;rewrite Same;reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.count V who hash base gate ds jobs);[exact H|cbn[SourceSchedulerDeferredCallerState.shared]in Same;rewrite Same;reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.lock V who hash base gate ds jobs);[exact H|exact Before].
 - eapply SourceSchedulerQueueActorMutexLocalSteps.tail;[exact H|exact Before].
 - cbn[SourceSchedulerDeferredCallerState.shared]in Same;subst out;exact Before.
 - cbn[SourceSchedulerDeferredCallerState.shared]in Same;subst out;exact Before.
Qed.
Theorem one hash base gate ds jobs s out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->SourceSchedulerQueueActorMutexProtocol.Valid V who s->SourceSchedulerQueueActorMutexProtocol.Valid V who out.
Proof.
 intro Run;destruct Run as[s out Actual Same|s next raw At Call|s records next raw At Permit Call|s next raw At Permit Call|s op next raw At Permit Call|s next result At Call|s next result At Call|s program event out next Call|s kept records next out Idle Own Layout Entry|s next out Idle Own Entry];intro Before.
 - eapply pure;[exact Actual|exact Same|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.read V who hash base gate ds jobs);[eapply SourceSchedulerCountReadCaller.call;[exact At|exact Call]|reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.tree V who hash base gate ds jobs);[eapply SourceSchedulerTreeModifyCaller.insert_call;[exact At|exact Permit|exact Call]|reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.tree V who hash base gate ds jobs);[eapply SourceSchedulerTreeModifyCaller.remove_call;[exact At|exact Permit|exact Call]|reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.count V who hash base gate ds jobs);[eapply SourceSchedulerCountModifyCaller.call;[exact At|exact Permit|exact Call]|reflexivity|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.lock V who hash base gate ds jobs);[eapply SourceSchedulerDeferredLockCaller.call;[exact At|exact Call]|exact Before].
 - eapply (SourceSchedulerQueueActorMutexLocalSteps.lock V who hash base gate ds jobs);[eapply SourceSchedulerDeferredLockCaller.acquire;[exact At|exact Call]|exact Before].
 - eapply SourceSchedulerQueueActorMutexLocalSteps.tail;[exact Call|exact Before].
 - unfold SourceSchedulerRawDeferredEntry.enqueue in Entry;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
   injection Entry as Out;subst out;exact Before.
 - unfold SourceSchedulerRawDeferredEntry.pop in Entry;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[result answer]|];[|discriminate].
   injection Entry as Out;subst out;exact Before.
Qed.
End Payload.
End SourceSchedulerQueueActorMutexCommands.
Print Assumptions SourceSchedulerQueueActorMutexCommands.one.
