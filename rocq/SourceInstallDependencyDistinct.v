(** The actual adjacent-dedup fold produces strictly increasing,
    duplicate-free dependencies from the proved source quicksort. *)
From Stdlib Require Import Lists.List Sorting.Sorted Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceInstallDependencyDedup SourceDependencyQSort SourceDependencyQSortCorrect.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDependencyDistinct.
Module D:=SourceInstallDependencyDedup.
Module Q:=SourceDependencyQSort.
Lemma indexed_strong xs:
 (forall i j,i<=j->j<length xs->nth i xs 0<=nth j xs 0)->StronglySorted Nat.le xs.
Proof.
 induction xs as[|x rest IH];intro Ordered;[constructor|].
 constructor.
 - apply IH;intros i j IJ Inside;exact(Ordered(S i)(S j)ltac:(lia)ltac:(cbn[length];lia)).
 - rewrite Forall_forall;intros value Member;apply In_nth_error in Member;destruct Member as[k At].
   assert(Inside:k<length rest)by(apply nth_error_Some;rewrite At;discriminate).
   pose proof(Ordered 0(S k)ltac:(lia)ltac:(cbn[length];lia))as Below.
   cbn[nth]in Below;apply nth_error_nth with(d:=0)in At;rewrite At in Below;exact Below.
Qed.
Theorem source_sorted xs:StronglySorted Nat.le(Q.all xs).
Proof.
 apply indexed_strong;intros i j IJ Inside;apply SourceDependencyQSortCorrect.all_sorted;[exact IJ|].
 unfold Q.all in Inside;rewrite(Permutation_length(Q.run_perm xs 0(length xs-1)))in Inside;exact Inside.
Qed.
Lemma squeeze_order xs:StronglySorted Nat.le xs->forall prev,Forall(fun value=>prev<=value)xs->
 StronglySorted Nat.lt(D.squeeze(Some prev)xs) /\ Forall(fun value=>prev<value)(D.squeeze(Some prev)xs).
Proof.
 intro Ordered;induction Ordered as[|x rest Tail IH Lower];intros prev All.
 - split;constructor.
 - inversion All as[|head tail Head Later];subst head tail.
   cbn[D.squeeze D.same];destruct(prev=?x)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst prev;apply IH;exact Later.
   + apply Nat.eqb_neq in Equal;assert(Before:prev<x)by lia.
     destruct(IH x Lower)as[Sorted Above];split.
     * constructor;assumption.
     * constructor;[exact Before|].
       eapply Forall_impl;[|exact Above];intros value Greater;exact(Nat.lt_trans _ _ _ Before Greater).
Qed.
Theorem strict xs:StronglySorted Nat.le xs->StronglySorted Nat.lt(D.run xs).
Proof.
 intro Ordered;rewrite D.exact;destruct Ordered as[|x rest Tail Lower];[constructor|].
 cbn[D.squeeze D.same];destruct(squeeze_order rest Tail x Lower)as[Sorted Above];constructor;assumption.
Qed.
Lemma strict_nodup xs:StronglySorted Nat.lt xs->NoDup xs.
Proof.
 intro Ordered;induction Ordered as[|x rest Tail IH Lower];constructor;[|exact IH].
 intro Member;rewrite Forall_forall in Lower;pose proof(Lower x Member);lia.
Qed.
Theorem source_distinct xs:NoDup(D.run(Q.all xs)).
Proof. apply strict_nodup;apply strict;apply source_sorted. Qed.
End SourceInstallDependencyDistinct.
Print Assumptions SourceInstallDependencyDistinct.source_distinct.
