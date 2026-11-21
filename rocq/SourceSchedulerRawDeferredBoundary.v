(** Observable completed boundaries of the paired execution. A returned
    pop key comes from the unique ready history; physical tree/count
    agreement is restored at rest even with unfinished reader calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish
 SourceSchedulerRoutedState SourceDeferredConcurrentRefs SourceDeferredConcurrentControl
 SourceDeferredCountRelease SourceDeferredTransactionView SourceDeferredCriticalResults
 SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceTypedRefProtocol
 SourceSchedulerReadyRecords SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredBoundary.
Lemma pop_member tree key:fst(SourceDeferredTreeValues.pop tree)=Some key->In key(SourceTreeCore.keys tree).
Proof.
 unfold SourceDeferredTreeValues.pop;destruct(SourceTreeCore.minimum tree)as[value|]eqn:Min;[|discriminate].
 cbn[fst];intro Reply;injection Reply as Equal;subst value;rewrite SourceTreeCore.minimum_head in Min.
 destruct(SourceTreeCore.keys tree)as[|head rest];[discriminate|];injection Min as Equal;subst head;left;reflexivity.
Qed.
Definition reply action tree:=match action with SourceDeferredTransactionView.Enqueue _=>None|SourceDeferredTransactionView.Pop=>fst(SourceDeferredTreeValues.pop tree)end.
Lemma result_phase action tree:SourceDeferredCriticalStages.phase(SourceDeferredTransactionView.result action tree)=SourceDeferredCriticalStages.Finished(reply action tree).
Proof. destruct action;[reflexivity|unfold SourceDeferredTransactionView.result,SourceDeferredCriticalResults.pop_result,reply;destruct(SourceDeferredTreeValues.pop tree);reflexivity]. Qed.
Section Payload.
Context(V:Type).
Theorem reserved_origin hash base gate ds jobs s tx key:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=Some tx->
 SourceSchedulerRawDeferredState.action tx=SourceDeferredTransactionView.Pop->fst(SourceDeferredTreeValues.pop(SourceSchedulerRawDeferredState.prior tx))=Some key->In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V s))).
Proof.
 intros[Routed[Raw Related]]Busy Action Reply;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;destruct Related as[Active[Trace[Aligned Origin]]].
 pose proof(proj1(proj2 Routed))as Buffers;destruct Buffers as[_[_[Included _]]].
 apply Included;apply Origin;apply pop_member;exact Reply.
Qed.
Theorem returned_origin hash base gate ds jobs s tx who final key:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=Some tx->
 SourceSchedulerRawDeferredState.action tx=SourceDeferredTransactionView.Pop->SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some final->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue final)=SourceDeferredCriticalStages.Finished(Some key)->
 In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V s))).
Proof.
 intros Before Busy Action Finish Phase;destruct(SourceSchedulerRawDeferredFinish.finished V hash base gate ds jobs s who final tx Before Busy Finish)as[out[Call[Valid[Queue Idle]]]].
 unfold SourceSchedulerRawDeferredFinish.finish in Call;rewrite Finish in Call;injection Call as Out;subst out;cbn[SourceSchedulerRawDeferredState.raw SourceDeferredConcurrentRefs.control]in Queue.
 rewrite Queue,result_phase,Action in Phase;unfold reply in Phase;injection Phase as Reply.
 eapply reserved_origin;[exact Before|exact Busy|exact Action|exact Reply].
Qed.
Theorem read_at_rest hash base gate ds jobs s owner raw who value:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=None->
 SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some(raw,SourceTypedRefProtocol.Read who value)->
 value=SourceTreeCore.size(SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s)).
Proof.
 intros[Routed[Raw Related]]Idle Tick;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
 rewrite(SourceDeferredCountRelease.read_value(SourceSchedulerRawDeferredState.raw V s)owner raw who value Raw Tick).
 rewrite(SourceSchedulerDeferredLock.inactive_agreement(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))(proj1 Raw)Inactive);rewrite Aligned;reflexivity.
Qed.
Theorem references_at_rest hash base gate ds jobs s:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=None->
 SourceTypedRefProtocol.Good(SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s)) /\
 SourceTypedRefProtocol.Good(SourceTreeCore.size(SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s)))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s)).
Proof.
 intros[Routed[Raw Related]]Idle;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
 rewrite Aligned;split;[exact(proj1(proj2 Raw))|].
 rewrite<-(SourceSchedulerDeferredLock.inactive_agreement(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))(proj1 Raw)Inactive);exact(proj1(proj2(proj2 Raw))).
Qed.
End Payload.
End SourceSchedulerRawDeferredBoundary.
Print Assumptions SourceSchedulerRawDeferredBoundary.returned_origin.
Print Assumptions SourceSchedulerRawDeferredBoundary.references_at_rest.
