(** Projection of concurrent deferred operations while one source caller
    awaits its exact tree callback. Other callers and count reads cannot
    replace the callback or its delayed reply. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefAwait SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredStageCallbacks
 SourceSchedulerDeferredLock SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceDeferredTreeAwait.
Lemma observed_tree s raw event out:SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->
 SourceDeferredConcurrentRefs.tree_ref out=raw.
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s));[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Lemma observed_count s raw event out:SourceDeferredConcurrentRefs.observe_count s raw event=Some out->
 SourceDeferredConcurrentRefs.tree_ref out=SourceDeferredConcurrentRefs.tree_ref s.
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s));[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Section Callback.
Context(callback:SourceTreeCore.Tree->SourceDeferredRefCalls.Reply*SourceTreeCore.Tree).
Inductive Step(who:nat):SourceDeferredConcurrentRefs.State->SourceDeferredConcurrentRefs.State->Prop:=
 |frame:forall s out,SourceDeferredConcurrentExecution.Step s out->
   SourceDeferredConcurrentRefs.tree_ref out=SourceDeferredConcurrentRefs.tree_ref s->Step who s out
 |write:forall s caller f raw,who<>caller->SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s)=Some(caller,f)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply caller(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.tree_ref s)=Some raw->
   Step who s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)raw(SourceDeferredConcurrentRefs.count_ref s))
 |tick:forall s caller raw event out,SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->
   SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->Step who s out.
Theorem projection who s out:Step who s out->SourceDeferredConcurrentExecution.Step s out /\
 SourceTypedRefAwait.Runs SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.tree_ref out).
Proof.
 intro Run;destruct Run as[s out Actual Frame|s caller f raw Different Permit Call|s caller raw event out Tick Observe];split.
 - exact Actual.
 - rewrite Frame;constructor.
 - eapply SourceDeferredConcurrentExecution.write_tree;[exact Permit|exact Call].
 - eapply SourceTypedRefAwait.more;[eapply SourceTypedRefAwait.other_call;[exact Different|exact Call]|constructor].
 - eapply SourceDeferredConcurrentExecution.tree_tick;[exact Tick|exact Observe].
 - rewrite(observed_tree s raw event out Observe);eapply SourceTypedRefAwait.more;[|constructor].
   destruct(Nat.eq_dec who caller)as[Same|Different].
   + subst caller;eapply SourceTypedRefAwait.advance;exact Tick.
   + eapply SourceTypedRefAwait.other_tick;[exact Different|exact Tick].
Qed.
Theorem fit who s out:Step who s out->
 SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref s)who)->
 SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref out)who).
Proof.
 intros Run Before;eapply SourceTypedRefAwait.preserved;[exact(proj2(projection who s out Run))|exact Before].
Qed.
Theorem returned who s out value:Step who s out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref s)who=SourceTypedRefProtocol.Returned(inr value)->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref out)who=SourceTypedRefProtocol.Returned(inr value).
Proof.
 intros Run Before;eapply SourceTypedRefAwait.returned_history;[exact(proj2(projection who s out Run))|exact Before].
Qed.
Theorem count_tick who s caller raw event out:
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->
 SourceDeferredConcurrentRefs.observe_count s raw event=Some out->Step who s out.
Proof.
 intros Tick Observe;eapply frame;[eapply SourceDeferredConcurrentExecution.count_tick;[exact Tick|exact Observe]|eapply observed_count;exact Observe].
Qed.
End Callback.
End SourceDeferredTreeAwait.
Print Assumptions SourceDeferredTreeAwait.projection.
Print Assumptions SourceDeferredTreeAwait.returned.
