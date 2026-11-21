(** Successful transaction setup determines the exact next tree callback.
    In reachable states the tree's modify-only history and cleared writer
    permission derive actual invocation availability. No fresh/quiescent
    reference or callback-permission oracle is supplied by the caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredProjection SourceSchedulerRoutedState
 SourceSchedulerRoutedQueue SourceDeferredTransactionRouting SourceDeferredTransactionView
 SourceDeferredTreeModifyOnly SourceDeferredConcurrentRefs SourceDeferredStageCallbacks
 SourceSchedulerDeferredLock SourceSchedulerMutex SourceTreeCore SourceDeferredRefCalls
 SourceTypedRefHistory SourceSchedulerTreeModifyCaller SourceDeferredCallerProgram
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerExecution.
Unset Implicit Arguments.
Module SourceSchedulerDeferredEntryCalls.
Section Payload.
Context(V:Type)(who:nat).
Theorem reachable hash base gate ds jobs s:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s).
Proof.
 intro Run;apply SourceDeferredTreeModifyOnly.initialized.
 exact(SourceSchedulerRawDeferredProjection.history V hash base gate ds jobs _ _ Run(SourceSchedulerRawDeferredState.initialized V hash base gate ds jobs)).
Qed.
Theorem enqueue_view s kept records out:SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->
 SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s) /\
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records).
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
 intro Call;injection Call as Out;subst out;split;reflexivity.
Qed.
Theorem pop_view s out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->
 SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s) /\
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=Some(who,SourceDeferredRefCalls.popTree).
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[next answer]|];[|discriminate].
 intro Call;injection Call as Out;subst out;split;reflexivity.
Qed.
Theorem available hash base gate ds jobs s op:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->SourceSchedulerRawDeferredState.transaction V s=None->
 exists raw,SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who op(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw.
Proof.
 intros[Routing[Raw Related]]Only Idle;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related.
 eapply SourceDeferredTreeModifyOnly.available;[exact Raw|exact Only|exact(proj1 Related)].
Qed.
Theorem enqueue hash base gate ds jobs s kept records next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists setup raw,
 SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some setup /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs setup /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))
 (SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V setup raw(SourceSchedulerTreeModifyCaller.InsertPending records next))).
Proof.
 intros Valid Only Idle Own Layout.
 destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs s who kept records Valid Idle Own Layout)as[setup[Entry After]].
 destruct(enqueue_view s kept records setup Entry)as[Same Permit].
 destruct(available hash base gate ds jobs s(SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))Valid Only Idle)as[raw Call].
 exists setup,raw;split;[exact Entry|split;[exact After|]].
 eapply SourceSchedulerDeferredCallerExecution.more;[eapply SourceSchedulerDeferredCallerSteps.enqueue_setup;[exact Idle|exact Own|exact Layout|exact Entry]|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.insert_start|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.insert_call;[reflexivity|exact Permit|cbn[SourceSchedulerTreeModifyCaller.shared];rewrite Same;exact Call]|constructor].
Qed.
Theorem pop hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->exists setup raw,
 SourceSchedulerRawDeferredEntry.pop V who s=Some setup /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs setup /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))
 (SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V setup raw(SourceSchedulerTreeModifyCaller.RemovePending next))).
Proof.
 intros Valid Only Idle Own.
 destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs s who Valid Idle Own)as[setup[Entry After]].
 destruct(pop_view s setup Entry)as[Same Permit].
 destruct(available hash base gate ds jobs s(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)Valid Only Idle)as[raw Call].
 exists setup,raw;split;[exact Entry|split;[exact After|]].
 eapply SourceSchedulerDeferredCallerExecution.more;[eapply SourceSchedulerDeferredCallerSteps.pop_setup;[exact Idle|exact Own|exact Entry]|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.remove_start|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.remove_call;[reflexivity|exact Permit|cbn[SourceSchedulerTreeModifyCaller.shared];rewrite Same;exact Call]|constructor].
Qed.
End Payload.
End SourceSchedulerDeferredEntryCalls.
Print Assumptions SourceSchedulerDeferredEntryCalls.reachable.
Print Assumptions SourceSchedulerDeferredEntryCalls.enqueue.
Print Assumptions SourceSchedulerDeferredEntryCalls.pop.
