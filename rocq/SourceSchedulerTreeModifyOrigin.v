(** A delayed tree callback in the paired scheduler retains its exact
    invocation. Every returned reply is linked to the actual old/new
    tree values at that callback release. *)
From ConLeche Require Import SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution SourceDeferredTreeAwait
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceTypedRefAwait SourceTypedRefModifyOrigin
 SourceTypedRefProtocol SourceTypedRefHistory SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerTreeModifyOrigin.
Section Payload.
Context(V:Type)(who:nat)(callback:SourceTreeCore.Tree->SourceDeferredRefCalls.Reply*SourceTreeCore.Tree).
Inductive Step hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |frame:forall s out,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s)->Step hash base gate ds jobs s out
 |raw:forall s next,SourceDeferredTreeAwait.Step who(SourceSchedulerRawDeferredState.raw V s)next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))->
   Step hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.raw V s next).
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out /\
 SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof.
 intro Run;destruct Run as[s out Actual Frame|s next Actual Frame];split.
 - exact Actual.
 - rewrite Frame;constructor.
 - apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredTreeAwait.projection callback who _ _ Actual))|exact Frame].
 - exact(proj2(SourceDeferredTreeAwait.projection callback who _ _ Actual)).
Qed.
Inductive Runs hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Lemma append first mid out:SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who first mid->SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who mid out->SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who first out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceTypedRefAwait.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem projection hash base gate ds jobs s out:Runs hash base gate ds jobs s out->
 SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof. intro Run;induction Run;[constructor|eapply append;[exact(proj2(one hash base gate ds jobs _ _ H))|exact IHRun]]. Qed.
Theorem preserved hash base gate ds jobs s out:Runs hash base gate ds jobs s out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|exact(proj1(one hash base gate ds jobs _ _ H))]]. Qed.
Definition called s raw:=SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))raw(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))).
Theorem modify_origin hash base gate ds jobs s raw out answer:
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet callback)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->Runs hash base gate ds jobs(called s raw)out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.Returned(inr answer)->exists before after old,
 SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who raw before /\
 SourceTypedRefProtocol.tick who before=Some(after,SourceTypedRefProtocol.Modify who old answer(snd(callback old))) /\ fst(callback old)=answer /\
 SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who after(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof.
 intros Call Run Reply;eapply SourceTypedRefModifyOrigin.called;[exact Call|exact(projection hash base gate ds jobs _ _ Run)|exact Reply].
Qed.
End Payload.
End SourceSchedulerTreeModifyOrigin.
Print Assumptions SourceSchedulerTreeModifyOrigin.modify_origin.
Print Assumptions SourceSchedulerTreeModifyOrigin.preserved.
