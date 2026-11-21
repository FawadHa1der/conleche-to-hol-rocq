(** A delayed count-read wait projects both to the actual paired
    scheduler and to the caller's protected reference invocation. Its
    resumed value is proved to come from an actual read release. *)
From ConLeche Require Import SourceSchedulerCountReadCaller SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution SourceDeferredCountAwait
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceTypedRefAwait SourceTypedRefReadOrigin
 SourceTypedRefProtocol SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceSchedulerCountReadOrigin.
Section Payload.
Context(V:Type)(who:nat).
Inductive Step hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |frame:forall s out,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s)->Step hash base gate ds jobs s out
 |raw:forall s next,SourceDeferredCountAwait.Step who(SourceSchedulerRawDeferredState.raw V s)next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))->
   Step hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.raw V s next).
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out /\
 SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof.
 intro Run;destruct Run as[s out Actual Frame|s next Actual Frame];split.
 - exact Actual.
 - rewrite Frame;constructor.
 - apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredCountAwait.projection who _ _ Actual))|exact Frame].
 - exact(proj2(SourceDeferredCountAwait.projection who _ _ Actual)).
Qed.
Theorem caller hash base gate ds jobs s out next:Step hash base gate ds jobs s out->
 SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs(SourceSchedulerCountReadCaller.mkState V s(SourceSchedulerCountReadCaller.Pending next))(SourceSchedulerCountReadCaller.mkState V out(SourceSchedulerCountReadCaller.Pending next)).
Proof.
 intro Run;destruct Run as[s out Actual Frame|s out Actual Frame].
 - apply SourceSchedulerCountReadCaller.frame;[exact Actual|exact Frame].
 - apply SourceSchedulerCountReadCaller.raw;[exact Actual|exact Frame].
Qed.
Inductive Runs hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Lemma append first mid out:SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who first mid->SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who mid out->SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who first out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceTypedRefAwait.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem projection hash base gate ds jobs s out:Runs hash base gate ds jobs s out->
 SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof. intro Run;induction Run;[constructor|eapply append;[exact(proj2(one hash base gate ds jobs _ _ H))|exact IHRun]]. Qed.
Theorem preserved hash base gate ds jobs s out:Runs hash base gate ds jobs s out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|exact(proj1(one hash base gate ds jobs _ _ H))]]. Qed.
Definition called s raw:=SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))raw).
Theorem read_origin hash base gate ds jobs s raw out value:
 SourceTypedRefHistory.invoke nat unit who SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->Runs hash base gate ds jobs(called s raw)out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.Returned(inl value)->exists before after,
 SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who raw before /\ SourceTypedRefProtocol.tick who before=Some(after,SourceTypedRefProtocol.Read who value) /\
 SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who after(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)).
Proof.
 intros Call Run Reply;eapply SourceTypedRefReadOrigin.called;[exact Call|exact(projection hash base gate ds jobs _ _ Run)|exact Reply].
Qed.
End Payload.
End SourceSchedulerCountReadOrigin.
Print Assumptions SourceSchedulerCountReadOrigin.read_origin.
Print Assumptions SourceSchedulerCountReadOrigin.preserved.
