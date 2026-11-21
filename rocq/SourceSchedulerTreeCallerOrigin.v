(** Pending source removals remember their actual invocation and the
    complete paired waiting history. The witness is derived at invocation
    and retained across every caller step, including delayed resumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerTreeModifyCaller SourceSchedulerTreeModifyOrigin
 SourceSchedulerPopReplyOrigin SourceSchedulerRawDeferredState SourceSchedulerReadyMonotone
 SourceDeferredConcurrentRefs SourceDeferredStageCallbacks SourceTypedRefHistory SourceTypedRefProtocol
 SourceTreeCore SourceDeferredRefCalls SourceDeferredCallerProgram SourceDeferredCallerEventReady.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerTreeCallerOrigin.
Section Payload.
Context(V:Type)(who:nat).
Definition Origin hash base gate ds jobs(s:SourceSchedulerTreeModifyCaller.State V):Prop:=
 match SourceSchedulerTreeModifyCaller.control V s with
 |SourceSchedulerTreeModifyCaller.RemovePending _=>exists initial raw,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs initial /\
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V initial))=Some(who,SourceDeferredRefCalls.popTree) /\
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V initial))=Some raw /\
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V initial raw)(SourceSchedulerTreeModifyCaller.shared V s)
 |_=>True end.
Lemma append hash base gate ds jobs first mid out:
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs first mid->
 SourceSchedulerTreeModifyOrigin.Step V who hash base gate ds jobs mid out->
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs first out.
Proof. intro Run;induction Run;intro Last;[eapply SourceSchedulerTreeModifyOrigin.more;[exact Last|constructor]|eapply SourceSchedulerTreeModifyOrigin.more;[exact H|apply IHRun;exact Last]]. Qed.
Theorem preserved hash base gate ds jobs s out:
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs s->Origin hash base gate ds jobs s->
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->Origin hash base gate ds jobs out.
Proof.
 intros Valid Before Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply];unfold Origin in *;cbn[SourceSchedulerTreeModifyCaller.invoked SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared].
 - exact I.
 - exists(SourceSchedulerTreeModifyCaller.shared V s),raw;split;[exact(proj1 Valid)|split;[exact Permit|split;[exact Call|constructor]]].
 - destruct(SourceSchedulerTreeModifyCaller.control V s);try exact I.
   destruct Before as[initial[raw[Initial[Permit[Call Trace]]]]];exists initial,raw;split;[exact Initial|split;[exact Permit|split;[exact Call|]]].
   eapply append;[exact Trace|apply SourceSchedulerTreeModifyOrigin.frame;assumption].
 - destruct(SourceSchedulerTreeModifyCaller.control V s);try exact I.
   destruct Before as[initial[raw[Initial[Permit[Call Trace]]]]];exists initial,raw;split;[exact Initial|split;[exact Permit|split;[exact Call|]]].
   eapply append;[exact Trace|apply SourceSchedulerTreeModifyOrigin.raw;assumption].
 - exact I.
 - exact I.
Qed.
Theorem ready hash base gate ds jobs s next key:Origin hash base gate ds jobs s->
 SourceSchedulerTreeModifyCaller.control V s=SourceSchedulerTreeModifyCaller.RemovePending next->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))who=SourceTypedRefProtocol.Returned(inr(inr(Some key)))->
 In key(SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerTreeModifyCaller.shared V s))).
Proof.
 unfold Origin;intros Before At Reply;rewrite At in Before;destruct Before as[initial[raw[Valid[Permit[Call Trace]]]]].
 eapply SourceSchedulerPopReplyOrigin.ready;[exact Valid|exact Permit|exact Call|exact Trace|exact Reply].
Qed.
Theorem trace hash base gate ds jobs s out:Origin hash base gate ds jobs s->
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerTreeModifyCaller.view V s)events(SourceSchedulerTreeModifyCaller.view V out) /\
 SourceDeferredCallerEventReady.Good(SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerTreeModifyCaller.shared V out)))events.
Proof.
 intros Before Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply].
 - exists[];split;[unfold SourceSchedulerTreeModifyCaller.view;rewrite At;constructor|constructor].
 - exists[];split;[unfold SourceSchedulerTreeModifyCaller.view;rewrite At;constructor|constructor].
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[SourceDeferredCallerProgram.Inserted records];split.
   + unfold SourceSchedulerTreeModifyCaller.view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
   + constructor;[exact I|constructor].
 - exists[SourceDeferredCallerProgram.Removed answer];split.
   + unfold SourceSchedulerTreeModifyCaller.view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
   + unfold SourceDeferredCallerEventReady.Good;apply Forall_cons.
     * destruct answer as[key|].
       -- exact(ready hash base gate ds jobs s next key Before At Reply).
       -- exact I.
     * apply Forall_nil.
Qed.
End Payload.
End SourceSchedulerTreeCallerOrigin.
Print Assumptions SourceSchedulerTreeCallerOrigin.preserved.
Print Assumptions SourceSchedulerTreeCallerOrigin.trace.
