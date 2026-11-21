(** A newly completed tree reply in a protected caller wait must be
    its actual modify release. Framed operations and other invocations
    cannot create that caller's reply. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceDeferredTreeAwait SourceDeferredConcurrentRefs SourceTypedRefAwait
 SourceTypedRefProtocol SourceTypedRefThreadFrames SourceTypedRefModifyOrigin SourceDeferredRefCalls SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredTreeReplyStep.
Theorem produced callback who s out answer:SourceDeferredTreeAwait.Step who s out->
 SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref s)who)->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref s)who<>SourceTypedRefProtocol.Returned(inr answer)->SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref out)who=SourceTypedRefProtocol.Returned(inr answer)->exists raw old,
 SourceTypedRefProtocol.tick who(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer(snd(callback old))) /\
 SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer(snd(callback old)))=Some out /\ fst(callback old)=answer.
Proof.
 intro Run;destruct Run as[s out Actual Frame|s caller f raw Different Permit Call|s caller raw event out Tick Observe];intros Fit Before Reply.
 - rewrite Frame in Reply;contradiction.
 - cbn[SourceDeferredConcurrentRefs.tree_ref]in Reply;rewrite(SourceTypedRefThreadFrames.invoke_other SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ caller _ raw Call who Different)in Reply;contradiction.
 - rewrite(SourceDeferredTreeAwait.observed_tree s raw event out Observe)in Reply.
   destruct(Nat.eq_dec who caller)as[Same|Different].
   + subst caller;destruct(SourceTypedRefModifyOrigin.completed SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback(SourceDeferredConcurrentRefs.tree_ref s)who raw event answer Fit Tick Reply)as[old[Event Value]].
     rewrite Event in Tick,Observe;exists raw,old;split;[exact Tick|split;assumption].
   + rewrite(SourceTypedRefThreadFrames.tick_other SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ caller raw event Tick who Different)in Reply;contradiction.
Qed.
End SourceDeferredTreeReplyStep.
Print Assumptions SourceDeferredTreeReplyStep.produced.
