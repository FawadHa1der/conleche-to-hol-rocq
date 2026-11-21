(** The structural search-order invariant is exactly strict order of the
    library's in-order key model. Exact rotation key preservation therefore
    transports search order, independently of cached balancing metadata. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeOrder.
Lemma append xs ys:StronglySorted Nat.lt(xs++ys)<->
 StronglySorted Nat.lt xs /\ StronglySorted Nat.lt ys /\ Forall(fun x=>Forall(Nat.lt x)ys)xs.
Proof.
 induction xs as[|x rest IH].
 - cbn[app];split;[intro Sorted;split;[constructor|split;[exact Sorted|constructor]]|intros[_[Sorted _]];exact Sorted].
 - cbn[app];split.
   + intro Sorted;inversion Sorted as[|h hs Tail Lower];subst h hs.
     destruct(proj1 IH Tail)as[Rest[Other Cross]];apply Forall_app in Lower;destruct Lower as[Before Across].
     split;[constructor;assumption|split;[exact Other|constructor;assumption]].
   + intros[Sorted[Other Cross]];inversion Sorted as[|h hs Rest Before];subst h hs.
     inversion Cross as[|h hs Across Tail];subst h hs;constructor.
     * apply(proj2 IH);split;[exact Rest|split;assumption].
     * apply Forall_app;split;assumption.
Qed.
Theorem flattened t:Ordered t->StronglySorted Nat.lt(keys t).
Proof.
 intro Order;induction Order as[|n k l r Left IHLeft Right IHRight Below Above];[constructor|].
 cbn[keys];apply(proj2(append(keys l)(k::keys r)));split;[exact IHLeft|split;[constructor;assumption|]].
 eapply Forall_impl;[|exact Below];intros x Before;constructor;[exact Before|].
 eapply Forall_impl;[|exact Above];intros y After;exact(Nat.lt_trans x k y Before After).
Qed.
Theorem structured t:StronglySorted Nat.lt(keys t)->Ordered t.
Proof.
 induction t as[|n k l IHLeft r IHRight];intro Sorted;[constructor|].
 cbn[keys]in Sorted;destruct(proj1(append(keys l)(k::keys r))Sorted)as[Left[Right Cross]].
 inversion Right as[|h hs Tail Above];subst h hs;constructor;[apply IHLeft;exact Left|apply IHRight;exact Tail| |exact Above].
 eapply Forall_impl;[|exact Cross];intros x Before;inversion Before;assumption.
Qed.
Theorem transport before after:keys before=keys after->Ordered before->Ordered after.
Proof. intros Keys Order;apply structured;rewrite<-Keys;apply flattened;exact Order. Qed.
Theorem minimum_least t key:Ordered t->minimum t=Some key->
 In key(keys t) /\ forall value,In value(keys t)->key<=value.
Proof.
 intros Order Min;rewrite minimum_head in Min;pose proof(flattened t Order)as Sorted.
 destruct(keys t)as[|head rest];[discriminate|];cbn[hd_error]in Min;injection Min as Equal;subst head.
 split;[left;reflexivity|intros value[Equal|Member];[subst value;lia|]].
 inversion Sorted as[|h hs Tail Lower];subst h hs;rewrite Forall_forall in Lower;pose proof(Lower value Member);lia.
Qed.
End SourceTreeOrder.
Print Assumptions SourceTreeOrder.transport.
Print Assumptions SourceTreeOrder.minimum_least.
