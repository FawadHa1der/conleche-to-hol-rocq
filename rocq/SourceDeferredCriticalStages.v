(** Separate value-level linearization points inside deferred critical
    sections. The tree changes before deferredN; unlocked count reads
    may observe that intermediate value. Exact size agreement is restored
    before the source unlock. Raw references and mutex control are joined
    in subsequent refinements. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeSet SourceDeferredTreeBatch SourceDeferredTreeValues.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredCriticalStages.
Inductive Phase:=EnqueueTree(records:list nat)|EnqueueCount(amount:nat)|PopTree|PopCount(key:nat)|Finished(answer:option nat).
Record State:=mkState{tree:Tree;count:nat;phase:Phase}.
Definition enqueue records value:=mkState value(size value)(EnqueueTree records).
Definition pop value:=mkState value(size value)PopTree.
Definition tick s:=match phase s with
 |EnqueueTree records=>Some(mkState(SourceDeferredTreeBatch.run records(tree s))(count s)(EnqueueCount(length records)))
 |EnqueueCount amount=>Some(mkState(tree s)(count s+amount)(Finished None))
 |PopTree=>let '(answer,value):=SourceDeferredTreeValues.pop(tree s)in
   Some(mkState value(count s)(match answer with None=>Finished None|Some key=>PopCount key end))
 |PopCount key=>Some(mkState(tree s)(count s-1)(Finished(Some key)))
 |Finished _=>None end.
Definition Valid s:=SourceTreeSet.WellFormed(tree s) /\ match phase s with
 |EnqueueTree records=>count s=size(tree s) /\ SourceDeferredTreeBatch.Fresh records(tree s)
 |EnqueueCount amount=>count s+amount=size(tree s)
 |PopTree=>count s=size(tree s)
 |PopCount _=>count s=S(size(tree s))
 |Finished _=>count s=size(tree s)end.
Theorem enqueue_initial records value:SourceTreeSet.WellFormed value->SourceDeferredTreeBatch.Fresh records value->Valid(enqueue records value).
Proof. intros Good Fresh;split;[exact Good|split;[reflexivity|exact Fresh]]. Qed.
Theorem pop_initial value:SourceTreeSet.WellFormed value->Valid(pop value).
Proof. intro Good;split;[exact Good|reflexivity]. Qed.
Theorem one s out:Valid s->tick s=Some out->Valid out.
Proof.
 destruct s as[value number pc];intros[Good Before]Run;destruct pc as[records|amount| |key|answer];
 cbn[tick phase tree count]in Run;cbn[phase tree count]in Before;try discriminate.
 - injection Run as Out;subst out;destruct Before as[Size Fresh].
   destruct(SourceDeferredTreeBatch.complete records value Good Fresh)as[After[Members Cardinality]].
   split;[exact After|cbn[phase tree count];rewrite Size;congruence].
 - injection Run as Out;subst out;split;[exact Good|exact Before].
 - pose proof(SourceDeferredTreeValues.popped value Good)as[After Result].
   destruct(SourceDeferredTreeValues.pop value)as[reply next]eqn:Pop;cbn[fst snd]in After,Result.
   injection Run as Out;subst out;split;[exact After|].
   destruct reply as[key|];cbn[phase tree count].
   + destruct Result as[Present[Least[Members Size]]];lia.
   + destruct Result as[Empty Same];subst next;exact Before.
 - injection Run as Out;subst out;split;[exact Good|cbn[phase tree count];lia].
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,tick s=Some mid->Runs mid out->Runs s out.
Theorem preserved s out:Runs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply one;eassumption]. Qed.
Theorem before_unlock s answer:Valid s->phase s=Finished answer->count s=size(tree s).
Proof. intros[_ Good]Phase;rewrite Phase in Good;exact Good. Qed.
Theorem enqueue_gap s amount:Valid s->phase s=EnqueueCount amount->count s+amount=size(tree s).
Proof. intros[_ Good]Phase;rewrite Phase in Good;exact Good. Qed.
Theorem pop_gap s key:Valid s->phase s=PopCount key->count s=S(size(tree s)).
Proof. intros[_ Good]Phase;rewrite Phase in Good;exact Good. Qed.
End SourceDeferredCriticalStages.
Print Assumptions SourceDeferredCriticalStages.one.
Print Assumptions SourceDeferredCriticalStages.before_unlock.
