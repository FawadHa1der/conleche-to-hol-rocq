(** Projection of concurrent deferred operations while one source caller
    awaits its count read. Other callers may issue new count calls;
    transactions and tree operations frame the count reference. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefAwait SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredStageCallbacks
 SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceDeferredCountAwait.
Lemma observed_count s raw event out:SourceDeferredConcurrentRefs.observe_count s raw event=Some out->
 SourceDeferredConcurrentRefs.count_ref out=raw.
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s));[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Lemma observed_tree s raw event out:SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->
 SourceDeferredConcurrentRefs.count_ref out=SourceDeferredConcurrentRefs.count_ref s.
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s));[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Inductive Step(who:nat):SourceDeferredConcurrentRefs.State->SourceDeferredConcurrentRefs.State->Prop:=
 |frame:forall s out,SourceDeferredConcurrentExecution.Step s out->
   SourceDeferredConcurrentRefs.count_ref out=SourceDeferredConcurrentRefs.count_ref s->Step who s out
 |read:forall s caller raw,who<>caller->SourceTypedRefHistory.invoke nat unit caller SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref s)=Some raw->
   Step who s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw)
 |write:forall s caller f raw,who<>caller->SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s)=Some(caller,f)->
   SourceTypedRefHistory.invoke nat unit caller(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.count_ref s)=Some raw->
   Step who s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw)
 |tick:forall s caller raw event out,SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->
   SourceDeferredConcurrentRefs.observe_count s raw event=Some out->Step who s out.
Theorem projection who s out:Step who s out->SourceDeferredConcurrentExecution.Step s out /\
 SourceTypedRefAwait.Runs nat unit(SourceTypedRefAwait.Get nat unit)who(SourceDeferredConcurrentRefs.count_ref s)(SourceDeferredConcurrentRefs.count_ref out).
Proof.
 intro Run;destruct Run as[s out Actual Frame|s caller raw Different Call|s caller f raw Different Permit Call|s caller raw event out Tick Observe];split.
 - exact Actual.
 - rewrite Frame;constructor.
 - eapply SourceDeferredConcurrentExecution.read;exact Call.
 - eapply SourceTypedRefAwait.more;[eapply SourceTypedRefAwait.other_call;[exact Different|exact Call]|constructor].
 - eapply SourceDeferredConcurrentExecution.write_count;[exact Permit|exact Call].
 - eapply SourceTypedRefAwait.more;[eapply SourceTypedRefAwait.other_call;[exact Different|exact Call]|constructor].
 - eapply SourceDeferredConcurrentExecution.count_tick;[exact Tick|exact Observe].
 - rewrite(observed_count s raw event out Observe);eapply SourceTypedRefAwait.more;[|constructor].
   destruct(Nat.eq_dec who caller)as[Same|Different].
   + subst caller;eapply SourceTypedRefAwait.advance;exact Tick.
   + eapply SourceTypedRefAwait.other_tick;[exact Different|exact Tick].
Qed.
Theorem fit who s out:Step who s out->
 SourceTypedRefAwait.Fits nat unit(SourceTypedRefAwait.Get nat unit)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref s)who)->
 SourceTypedRefAwait.Fits nat unit(SourceTypedRefAwait.Get nat unit)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref out)who).
Proof.
 intros Run Before;eapply SourceTypedRefAwait.preserved;[exact(proj2(projection who s out Run))|exact Before].
Qed.
Theorem returned who s out value:Step who s out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref s)who=SourceTypedRefProtocol.Returned(inl value)->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref out)who=SourceTypedRefProtocol.Returned(inl value).
Proof.
 intros Run Before;eapply SourceTypedRefAwait.returned_history;[exact(proj2(projection who s out Run))|exact Before].
Qed.
Theorem tree_tick who s caller raw event out:
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->
 SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->Step who s out.
Proof.
 intros Tick Observe;eapply frame;[eapply SourceDeferredConcurrentExecution.tree_tick;[exact Tick|exact Observe]|eapply observed_tree;exact Observe].
Qed.
End SourceDeferredCountAwait.
Print Assumptions SourceDeferredCountAwait.projection.
Print Assumptions SourceDeferredCountAwait.returned.
