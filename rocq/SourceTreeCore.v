(** Pinned Std.DTreeMap.Internal specialized to the scheduler's Nat/unit
    TreeSet. Cached sizes are retained; search order and balance are
    separate invariants, as in the actual library representation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTreeCore.
Inductive Tree:=Leaf|Inner(size key:nat)(left right:Tree).
Definition size t:=match t with Leaf=>0|Inner n _ _ _=>n end.
Fixpoint keys t:=match t with Leaf=>[]|Inner _ k l r=>keys l++k::keys r end.
Definition RootBalance left right:=left+right<=1 \/ (left<=3*right /\ right<=3*left).
Inductive Balanced:Tree->Prop:=
 |balanced_leaf:Balanced Leaf
 |balanced_inner:forall n k l r,Balanced l->Balanced r->RootBalance(size l)(size r)->
   n=size l+1+size r->Balanced(Inner n k l r).
Inductive Ordered:Tree->Prop:=
 |ordered_leaf:Ordered Leaf
 |ordered_inner:forall n k l r,Ordered l->Ordered r->
   Forall(fun x=>x<k)(keys l)->Forall(fun x=>k<x)(keys r)->Ordered(Inner n k l r).
Fixpoint contains key t:=match t with Leaf=>false|Inner _ k l r=>match Nat.compare key k with
 |Lt=>contains key l|Eq=>true|Gt=>contains key r end end.
Fixpoint minimum t:=match t with Leaf=>None|Inner _ k l _=>match l with
 |Leaf=>Some k|Inner _ _ _ _=>minimum l end end.
Theorem size_exact t:Balanced t->size t=length(keys t).
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];[reflexivity|].
 cbn[size keys];rewrite length_app;cbn[length];rewrite<-IHLeft,<-IHRight;lia.
Qed.
Theorem keys_empty t:keys t=[]<->t=Leaf.
Proof.
 destruct t as[|n k l r];[tauto|split;[intro Empty|discriminate]].
 apply(f_equal(@length nat))in Empty;cbn[keys]in Empty;rewrite length_app in Empty;cbn[length]in Empty;lia.
Qed.
Theorem contains_sound t:forall key,contains key t=true->In key(keys t).
Proof.
 induction t as[|n k l IHLeft r IHRight];intros key Found;[discriminate|].
 cbn[contains]in Found;cbn[keys];apply in_app_iff.
 destruct(Nat.compare key k)eqn:Compare.
 - apply Nat.compare_eq_iff in Compare;subst key;right;left;reflexivity.
 - left;apply IHLeft;exact Found.
 - right;right;apply IHRight;exact Found.
Qed.
Theorem contains_complete t:Ordered t->forall key,In key(keys t)->contains key t=true.
Proof.
 intro Order;induction Order as[|n k l r Left IHLeft Right IHRight Below Above];intros key Member;[contradiction|].
 cbn[keys]in Member;apply in_app_iff in Member;cbn[In]in Member;cbn[contains].
 rewrite Forall_forall in Below,Above.
 destruct(Nat.compare key k)eqn:Compare;[reflexivity| |].
 - apply Nat.compare_lt_iff in Compare;apply IHLeft;destruct Member as[InLeft|[Equal|InRight]];[exact InLeft|subst key;lia|pose proof(Above key InRight);lia].
 - apply Nat.compare_gt_iff in Compare;apply IHRight;destruct Member as[InLeft|[Equal|InRight]];[pose proof(Below key InLeft);lia|subst key;lia|exact InRight].
Qed.
Theorem contains_exact t:Ordered t->forall key,contains key t=true<->In key(keys t).
Proof. intros Order key;split;[apply contains_sound|apply contains_complete;exact Order]. Qed.
Theorem minimum_head t:minimum t=hd_error(keys t).
Proof.
 induction t as[|n k l IHLeft r IHRight];[reflexivity|].
 destruct l as[|ln lk ll lr];[reflexivity|].
 change(minimum(Inner ln lk ll lr)=hd_error(keys(Inner ln lk ll lr)++k::keys r));rewrite IHLeft.
 assert(Nonempty:keys(Inner ln lk ll lr)<>[])by(intro Empty;apply keys_empty in Empty;discriminate).
 destruct(keys(Inner ln lk ll lr))as[|head rest]eqn:Keys;[contradiction|reflexivity].
Qed.
End SourceTreeCore.
Print Assumptions SourceTreeCore.contains_exact.
Print Assumptions SourceTreeCore.minimum_head.
