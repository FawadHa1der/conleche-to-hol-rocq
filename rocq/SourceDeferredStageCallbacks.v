(** The deferred source program selects exactly one tree or count
    callback at each stage. Its actual modify reply determines the next
    stage, and completing a writer clears that reference's permission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredStageCallbacks.
Definition tree(phase:SourceDeferredCriticalStages.Phase):option(SourceTreeCore.Tree->SourceDeferredRefCalls.Reply*SourceTreeCore.Tree):=match phase with
 |SourceDeferredCriticalStages.EnqueueTree records=>Some(fun value=>(inl tt,SourceDeferredTreeBatch.run records value))
 |SourceDeferredCriticalStages.PopTree=>Some SourceDeferredRefCalls.popTree|_=>None end.
Definition count(phase:SourceDeferredCriticalStages.Phase):option(nat->unit*nat):=match phase with
 |SourceDeferredCriticalStages.EnqueueCount amount=>Some(fun value=>(tt,value+amount))
 |SourceDeferredCriticalStages.PopCount _=>Some(fun value=>(tt,value-1))|_=>None end.
Definition tree_permit s:=match SourceSchedulerDeferredLock.active s,tree(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))with
 |Some owner,Some f=>Some(owner,f)|_,_=>None end.
Definition count_permit s:=match SourceSchedulerDeferredLock.active s,count(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))with
 |Some owner,Some f=>Some(owner,f)|_,_=>None end.
Theorem tree_owner s owner f:tree_permit s=Some(owner,f)->SourceSchedulerDeferredLock.active s=Some owner /\ tree(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))=Some f.
Proof.
 unfold tree_permit;destruct(SourceSchedulerDeferredLock.active s)as[who|]eqn:Active;destruct(tree(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)))as[callback|]eqn:Call;try discriminate.
 intro Equal;injection Equal as Owner Function;subst who callback;split;reflexivity.
Qed.
Theorem count_owner s owner f:count_permit s=Some(owner,f)->SourceSchedulerDeferredLock.active s=Some owner /\ count(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))=Some f.
Proof.
 unfold count_permit;destruct(SourceSchedulerDeferredLock.active s)as[who|]eqn:Active;destruct(count(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)))as[callback|]eqn:Call;try discriminate.
 intro Equal;injection Equal as Owner Function;subst who callback;split;reflexivity.
Qed.
Theorem tree_exclusive phase f:tree phase=Some f->count phase=None.
Proof. destruct phase;cbn[tree count];intro Call;discriminate||reflexivity. Qed.
Theorem count_exclusive phase f:count phase=Some f->tree phase=None.
Proof. destruct phase;cbn[tree count];intro Call;discriminate||reflexivity. Qed.
Theorem tree_step q f reply value:tree(SourceDeferredCriticalStages.phase q)=Some f->f(SourceDeferredCriticalStages.tree q)=(reply,value)->exists out,
 SourceDeferredCriticalStages.tick q=Some out /\ SourceDeferredCriticalStages.tree out=value /\ SourceDeferredCriticalStages.count out=SourceDeferredCriticalStages.count q /\ tree(SourceDeferredCriticalStages.phase out)=None.
Proof.
 destruct q as[current number pc];destruct pc as[records|amount| |key|answer];cbn[SourceDeferredCriticalStages.phase SourceDeferredCriticalStages.tree tree];intro Call;try discriminate;
 injection Call as Function;subst f;intro Result.
 - injection Result as Reply Value;subst reply value.
   exists(SourceDeferredCriticalStages.mkState(SourceDeferredTreeBatch.run records current)number(SourceDeferredCriticalStages.EnqueueCount(length records)));split;[reflexivity|split;[reflexivity|split;reflexivity]].
 - unfold SourceDeferredRefCalls.popTree in Result;destruct(SourceDeferredTreeValues.pop current)as[result next]eqn:Pop;cbn[fst snd]in Result.
   injection Result as Reply Value;subst reply value.
   exists(SourceDeferredCriticalStages.mkState next number(match result with None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end)).
   split;[cbn[SourceDeferredCriticalStages.tick SourceDeferredCriticalStages.phase SourceDeferredCriticalStages.tree SourceDeferredCriticalStages.count];rewrite Pop;reflexivity|split;[reflexivity|split;[reflexivity|destruct result;reflexivity]]].
Qed.
Theorem count_step q f reply value:count(SourceDeferredCriticalStages.phase q)=Some f->f(SourceDeferredCriticalStages.count q)=(reply,value)->exists out,
 SourceDeferredCriticalStages.tick q=Some out /\ SourceDeferredCriticalStages.tree out=SourceDeferredCriticalStages.tree q /\ SourceDeferredCriticalStages.count out=value /\
 tree(SourceDeferredCriticalStages.phase out)=None /\ count(SourceDeferredCriticalStages.phase out)=None /\ exists answer,SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.Finished answer.
Proof.
 destruct q as[current number pc];destruct pc as[records|amount| |key|answer];cbn[SourceDeferredCriticalStages.phase SourceDeferredCriticalStages.count count];intro Call;try discriminate;
 injection Call as Function;subst f;intro Result;injection Result as Reply Value;subst reply value.
 - exists(SourceDeferredCriticalStages.mkState current(number+amount)(SourceDeferredCriticalStages.Finished None));split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists None;reflexivity]]]]].
 - exists(SourceDeferredCriticalStages.mkState current(number-1)(SourceDeferredCriticalStages.Finished(Some key)));split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists(Some key);reflexivity]]]]].
Qed.
Theorem advance s who out:SourceSchedulerDeferredLock.active s=Some who->SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s)=Some out->
 SourceSchedulerDeferredLock.advance who s=Some(SourceSchedulerDeferredLock.mkState(SourceSchedulerDeferredLock.mutex s)out(SourceSchedulerDeferredLock.active s)).
Proof. intros Active Tick;unfold SourceSchedulerDeferredLock.advance;rewrite Active,Nat.eqb_refl,Tick;reflexivity. Qed.
End SourceDeferredStageCallbacks.
Print Assumptions SourceDeferredStageCallbacks.tree_step.
Print Assumptions SourceDeferredStageCallbacks.count_step.
