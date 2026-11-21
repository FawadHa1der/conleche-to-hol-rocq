(** Actual unlock reconciles the reserved ownership result with the
    physical queue after arbitrary interleaved scheduler and reader steps.
    The caller result is available only at this completed boundary. *)
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceDeferredConcurrentRefs SourceDeferredConcurrentControl SourceDeferredTransactionView
 SourceDeferredCriticalStages SourceDeferredCriticalResults SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredFinish.
Lemma completed action tree out answer:SourceDeferredCriticalStages.Runs(SourceDeferredTransactionView.start action tree)out->SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.Finished answer->out=SourceDeferredTransactionView.result action tree.
Proof.
 destruct action;intros Run Phase;[eapply SourceDeferredCriticalResults.enqueue_exact|eapply SourceDeferredCriticalResults.pop_exact];[exact Run|exact Phase|exact Run|exact Phase].
Qed.
Section Payload.
Context(V:Type).
Definition finish who(s:SourceSchedulerRawDeferredState.State V):=match SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))with
 |None=>None|Some next=>Some(SourceSchedulerRawDeferredState.mkState V(SourceSchedulerRawDeferredState.routing V s)(SourceDeferredConcurrentRefs.mkState next(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s)))None)end.
Theorem finished hash base gate ds jobs s who final tx:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=Some tx->
 SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some final->exists out,finish who s=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=SourceDeferredTransactionView.result(SourceSchedulerRawDeferredState.action tx)(SourceSchedulerRawDeferredState.prior tx) /\ SourceSchedulerRawDeferredState.transaction V out=None.
Proof.
 intros[Routed[Raw Related]]Busy Finish;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;destruct Related as[Active[Trace[Aligned Origin]]].
 destruct(SourceDeferredConcurrentControl.finish_shape who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))final Finish)as[Queue[Inactive[answer Phase]]].
 assert(Result:SourceSchedulerDeferredLock.queue final=SourceDeferredTransactionView.result(SourceSchedulerRawDeferredState.action tx)(SourceSchedulerRawDeferredState.prior tx)).
 {rewrite Queue;eapply completed;[exact Trace|exact Phase]. }
 unfold finish;rewrite Finish;eexists;split;[reflexivity|split].
 - split;[exact Routed|split;[eapply SourceDeferredConcurrentControl.finished;[exact Raw|exact Finish]|]].
   unfold SourceSchedulerRawDeferredState.Related;cbn[SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing SourceDeferredConcurrentRefs.control];split;[exact Inactive|rewrite Result;exact Aligned].
 - split;[exact Result|reflexivity].
Qed.
End Payload.
End SourceSchedulerRawDeferredFinish.
Print Assumptions SourceSchedulerRawDeferredFinish.finished.
