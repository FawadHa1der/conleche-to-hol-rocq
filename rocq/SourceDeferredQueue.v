(** The actual reference calls preserve the deferred tree/count agreement.
    Freshness is retained explicitly at this layer; scheduler token
    ownership must discharge it before arbitrary enqueue histories. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeSet SourceTreeBalanceLeft
 SourceDeferredTreeValues SourceDeferredTreeBatch SourceDeferredRefCalls.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredQueue.
Module T:=SourceTreeSet.
Module V:=SourceDeferredTreeValues.
Module B:=SourceDeferredTreeBatch.
Module R:=SourceDeferredRefCalls.
Definition Valid t s:=T.WellFormed t /\ R.Ready t(size t)s.
Theorem initial:Valid Leaf R.initial.
Proof. split;[apply T.empty|apply R.initialized]. Qed.
Theorem enqueue owner records t s:Valid t s->B.Fresh records t->exists out,
 R.enqueue owner records s=Some out /\ Valid(B.run records t)out /\
 (forall x,In x(keys(B.run records t))<->In x records \/ In x(keys t)) /\
 size(B.run records t)=size t+length records.
Proof.
 intros[Tree Refs]Fresh;destruct(B.complete records t Tree Fresh)as[Good[Members Size]].
 destruct(R.enqueue_complete owner records t(size t)s Refs)as[out[Run Ready]].
 exists out;split;[exact Run|split;[split;[exact Good|rewrite Size;exact Ready]|split;assumption]].
Qed.
Theorem value t:T.WellFormed t->R.popped t(size t)=(fst(V.pop t),(snd(V.pop t),size(snd(V.pop t)))).
Proof.
 intro Good;unfold R.popped;destruct(size t=?0)eqn:Zero.
 - apply Nat.eqb_eq in Zero;pose proof(SourceTreeBalanceLeft.zero t(proj1 Good)Zero)as Empty;subst t;reflexivity.
 - apply Nat.eqb_neq in Zero;destruct(V.positive_pop t Good ltac:(lia))as[key[Reply[Valid[Size[Present[Least Members]]]]]].
   destruct(V.pop t)as[answer next]eqn:Pop;cbn[fst snd]in *;subst answer;f_equal;f_equal;lia.
Qed.
Theorem pop owner t s:Valid t s->exists out,
 R.pop owner s=Some(out,fst(V.pop t)) /\ Valid(snd(V.pop t))out /\
 match fst(V.pop t)with
 |None=>t=Leaf /\ snd(V.pop t)=t
 |Some key=>In key(keys t) /\ (forall x,In x(keys t)->key<=x) /\
   (forall x,In x(keys(snd(V.pop t)))<->x<>key /\ In x(keys t)) /\
   S(size(snd(V.pop t)))=size t end.
Proof.
 intros[Tree Refs];destruct(R.pop_complete owner t(size t)s Refs)as[out[Run Ready]].
 rewrite(value t Tree)in Run,Ready;cbn[fst snd]in Run,Ready.
 destruct(V.popped t Tree)as[Good Outcome].
 exists out;split;[exact Run|split;[split;assumption|exact Outcome]].
Qed.
End SourceDeferredQueue.
Print Assumptions SourceDeferredQueue.enqueue.
Print Assumptions SourceDeferredQueue.pop.
