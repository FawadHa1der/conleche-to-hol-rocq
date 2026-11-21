(** Locked transaction setup preserves both actual reference states and
    the caller's availability invariant. Its exact source phase is derived
    from the computed setup, including the physical pop selection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerActorQuiet SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRoutedState SourceSchedulerRoutedQueue SourceDeferredTransactionRouting SourceDeferredTransactionView
 SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerTreeFramedComplete SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerFramedEntry.
Section Payload.
Context(V:Type)(who:nat).
Definition refs(s out:SourceSchedulerRawDeferredState.State V):=
 SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s) /\
 SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s).
Theorem frame s out program next:refs s out->SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Ready V s program)(SourceSchedulerDeferredCallerState.Ready V out next).
Proof. intros[T C];split;intros _;unfold SourceSchedulerActorQuiet.treePhase,SourceSchedulerActorQuiet.countPhase;cbn[SourceSchedulerDeferredCallerState.shared];[rewrite T|rewrite C];reflexivity. Qed.
Theorem enqueue_view s kept records out:SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->
 refs s out /\ SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)))=SourceDeferredCriticalStages.EnqueueTree records.
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
 intro Call;injection Call as Out;subst out;split;[split;reflexivity|split;reflexivity].
Qed.
Theorem pop_view s out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->
 refs s out /\ SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)))=SourceDeferredCriticalStages.PopTree /\
 SourceSchedulerTreeFramedComplete.selected V out=SourceSchedulerTreeFramedComplete.selected V s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[next answer]|];[|discriminate].
 intro Call;injection Call as Out;subst out;split;[split;reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
Theorem enqueue hash base gate ds jobs s kept records next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))->
 SourceSchedulerRawDeferredState.transaction V s=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V out) /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next)) /\
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)))=SourceDeferredCriticalStages.EnqueueTree records /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next)).
Proof.
 intros Valid Only Quiet Idle Own Layout.
 destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs s who kept records Valid Idle Own Layout)as[out[Entry After]].
 destruct(enqueue_view s kept records out Entry)as[Refs[Active Phase]].
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next))).
 { eapply SourceSchedulerActorQuiet.more;[eapply SourceSchedulerDeferredCallerSteps.enqueue_setup;[exact Idle|exact Own|exact Layout|exact Entry]|apply frame;exact Refs|constructor]. }
 exists out;split;[exact After|split].
 - unfold SourceDeferredTreeModifyOnly.Only;rewrite(proj1 Refs);exact Only.
 - split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Active|split;[exact Phase|exact Run]]].
Qed.
Theorem pop hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))->
 SourceSchedulerRawDeferredState.transaction V s=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V out) /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next)) /\
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some who /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)))=SourceDeferredCriticalStages.PopTree /\
 SourceSchedulerTreeFramedComplete.selected V out=SourceSchedulerTreeFramedComplete.selected V s /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next)).
Proof.
 intros Valid Only Quiet Idle Own.
 destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs s who Valid Idle Own)as[out[Entry After]].
 destruct(pop_view s out Entry)as[Refs[Active[Phase Selected]]].
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next))).
 { eapply SourceSchedulerActorQuiet.more;[eapply SourceSchedulerDeferredCallerSteps.pop_setup;[exact Idle|exact Own|exact Entry]|apply frame;exact Refs|constructor]. }
 exists out;split;[exact After|split].
 - unfold SourceDeferredTreeModifyOnly.Only;rewrite(proj1 Refs);exact Only.
 - split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Active|split;[exact Phase|split;[exact Selected|exact Run]]]].
Qed.
End Payload.
End SourceSchedulerFramedEntry.
Print Assumptions SourceSchedulerFramedEntry.enqueue.
Print Assumptions SourceSchedulerFramedEntry.pop.
