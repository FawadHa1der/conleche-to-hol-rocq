(** Source lexicographic hoist keys and their total merge-sort order. Keys
    include the original position; the sorted permutation is unique, so
    representation-level merge scheduling cannot change the result. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia
  Structures.Orders Sorting.Permutation Sorting.Sorted Sorting.Mergesort.
From ConLeche Require Import Syntax SourceHoistWalk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistSort.
Module Key.
Definition t:=(nat*nat*nat)%type.
Definition ltb(x y:t):=let '(a,s,k):=x in let '(b,t,l):=y in
  (a <? b)||((a=?b)&&((s <? t)||((s=?t)&&(k <? l)))).
Definition leb(x y:t):=negb(ltb y x).
Infix "<=?" :=leb(at level 70,no associativity).
Lemma le_spec : forall a s k b t l,leb(a,s,k)(b,t,l)=true <->
  a<b \/(a=b /\(s<t \/(s=t /\k<=l))).
Proof.
  intros;unfold leb,ltb;rewrite negb_true_iff.
  repeat first[rewrite orb_false_iff|rewrite andb_false_iff|rewrite Nat.ltb_ge|rewrite Nat.eqb_neq].
  intuition lia.
Qed.
Theorem leb_total : forall x y,leb x y=true \/leb y x=true.
Proof. intros[[a s]k][[b t]l];rewrite !le_spec;lia. Qed.
Lemma trans : forall x y z,leb x y=true ->leb y z=true ->leb x z=true.
Proof. intros[[a s]k][[b t]l][[c u]m];rewrite !le_spec;intuition lia. Qed.
Lemma antisym : forall x y,leb x y=true ->leb y x=true ->x=y.
Proof. intros[[a s]k][[b t]l];rewrite !le_spec;intros h h';assert(a=b /\s=t /\k=l)by(intuition lia);intuition congruence. Qed.
Lemma refl : forall x,leb x x=true.
Proof. intros[[a s]k];rewrite le_spec;auto. Qed.
End Key.
Module KSort:=Mergesort.Sort Key.
Definition key target k:=match nth k target None with Some t=>(t,0,k)|None=>(k,1,k)end.
Definition position(k:Key.t):=snd k.
Definition order target size:=map position(KSort.sort(map(key target)(seq 0 size))).
Lemma position_key : forall target k,position(key target k)=k.
Proof. intros;unfold key,position;destruct(nth k target None);reflexivity. Qed.
Theorem order_permutation : forall target size,Permutation(order target size)(seq 0 size).
Proof.
  intros target size;unfold order.
  pose proof(Permutation_map position(Permutation_sym(KSort.Permuted_sort(map(key target)(seq 0 size)))))as hp.
  rewrite map_map in hp;rewrite(map_ext (fun k=>position(key target k))(fun k=>k)(position_key target))in hp.
  rewrite map_id in hp;exact hp.
Qed.
Lemma sorted_head : forall x xs,StronglySorted(fun a b=>Key.leb a b=true)(x::xs) ->
  forall y,In y(x::xs) ->Key.leb x y=true.
Proof.
  intros x xs hs y[<-|hi];[apply Key.refl|inversion hs;subst;rewrite Forall_forall in *;auto].
Qed.
Theorem sorted_unique : forall xs ys,Permutation xs ys ->
  StronglySorted(fun a b=>Key.leb a b=true)xs ->StronglySorted(fun a b=>Key.leb a b=true)ys ->xs=ys.
Proof.
  induction xs as[|x xs ih];intros ys hp hx hy.
  - symmetry;apply Permutation_nil;exact hp.
  - destruct ys as[|y ys];[apply Permutation_length in hp;cbn[length]in hp;lia|].
    assert(hxy:Key.leb x y=true).
    { apply(sorted_head x xs hx);eapply Permutation_in;[apply Permutation_sym;exact hp|left;reflexivity]. }
    assert(hyx:Key.leb y x=true).
    { apply(sorted_head y ys hy);eapply Permutation_in;[exact hp|left;reflexivity]. }
    pose proof(Key.antisym x y hxy hyx)as he;subst y.
    f_equal;apply ih;[apply Permutation_cons_inv in hp;exact hp|inversion hx;assumption|inversion hy;assumption].
Qed.
Theorem sort_unique : forall xs ys,Permutation xs ys ->StronglySorted(fun a b=>Key.leb a b=true)ys ->KSort.sort xs=ys.
Proof.
  intros xs ys hp hs;apply sorted_unique.
  - eapply Permutation_trans;[apply Permutation_sym,KSort.Permuted_sort|exact hp].
  - apply KSort.StronglySorted_sort;exact Key.trans.
  - exact hs.
Qed.
Lemma nth_sequence : forall A(ds:list A)default,map(fun k=>nth k ds default)(seq 0(length ds))=ds.
Proof.
  intros A ds;induction ds as[|d ds ih];intro default;[reflexivity|].
  cbn[length seq map nth];rewrite <-seq_shift,map_map;cbn[nth];rewrite ih;reflexivity.
Qed.
Definition applyHoist(ds:list Declaration)target:=
  (map(fun k=>nth k ds(DeclBasis BasisFalse))(order target(length ds)),
   flat_map(fun k=>decl_names(nth k ds(DeclBasis BasisFalse)))
     (filter(fun k=>match nth k target None with Some _=>true|None=>false end)(seq 0(length ds)))).
Theorem permutation : forall ds target,Permutation(fst(applyHoist ds target))ds.
Proof.
  intros ds target;unfold applyHoist;cbn[fst].
  pose proof(Permutation_map(fun k=>nth k ds(DeclBasis BasisFalse))(order_permutation target(length ds)))as hp.
  rewrite nth_sequence in hp;exact hp.
Qed.
End SourceHoistSort.
Print Assumptions SourceHoistSort.sort_unique.
Print Assumptions SourceHoistSort.permutation.
